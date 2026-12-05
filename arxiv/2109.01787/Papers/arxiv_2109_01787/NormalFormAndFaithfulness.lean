module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Beridze, L. Davitadze, "On the subgroup
   of $B_4$ that contains the kernel of Burau representation", arXiv:2109.01787,
   https://arxiv.org/abs/2109.01787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01787.BraidRelations
public import Papers.arxiv_2109_01787.GorinLinKernel
public import Papers.arxiv_2109_01787.QuotientStructure

import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Normal Form of Burau Kernel Elements (Theorem `2.3`) and Faithfulness Criterion (Corollary `2.4`)

This module completes the formalization of Beridze and Davitadze's paper on `B_4`, establishing
Theorem `2.3` (`K ≤ G = ⟨τ, Δ⟩` and the normal form `(15)` for any non-identity element of `K`
after conjugation in `H`) and Corollary `2.4` (faithfulness of the 4-strand reduced Burau
representation `ρ_4` iff no normal-form matrix product `(16)` equals `1`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_01787.theorem_2_3_kernel_le_G`,
  `Papers.arxiv_2109_01787.reducedBurauCol_ker_le_G`: containment of the Burau kernel in
  `G = ⟨τ, Δ⟩`.
- `Papers.arxiv_2109_01787.beta_zpow_not_mem_burauKernel`: no non-zero power `β^n` lies in
  `burauKernel`.
- `Papers.arxiv_2109_01787.theorem_2_3_normal_form`,
  `Papers.arxiv_2109_01787.theorem_2_3`: Theorem `2.3` (``).
- `Papers.arxiv_2109_01787.rhoMatrix_normalFormBraid`: explicit evaluation
  `rhoMatrix (normalFormBraid m is) = normalFormMatrix m is.reverse`.
- `Papers.arxiv_2109_01787.corollary_2_4`,
  `Papers.arxiv_2109_01787.corollary_2_4_nonempty`,
  `Papers.arxiv_2109_01787.corollary_2_4_reducedBurauCol`: Corollary `2.4` (``).
- Non-vacuity checks: `normalFormMatrix_zero_nil_ne_one`, `normalFormBraid_neg_four_two_two_eq`,
  `normalFormMatrix_neg_four_two_two_ne_one`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 187–199`), equations `(3)`–`(4)`.
  - Theorem `2.3` (``, `lines 701–711`), equations `(14)`–`(15)`.
  - Corollary `2.4` (``, `lines 712–717`), equation `(16)`.

## Formalization Notes

None in the statements formalized here (`Theorem 2.3` and `Corollary 2.4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_01787

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial

/-! ### 1. Kernel Containment in `G` and Non-Membership of `β^n` -/

/-- The kernel `burauKernel = ker(ρ₄)` is contained in `G = ⟨τ, Δ⟩` (Theorem `2.3`, first
part). -/
theorem theorem_2_3_kernel_le_G : burauKernel ≤ G :=
  le_trans burauKernel_le_H H_le_G

/-- The kernel of `reducedBurauCol 4 tUnit` is contained in `G = ⟨τ, Δ⟩`. -/
theorem reducedBurauCol_ker_le_G : (reducedBurauCol 4 tUnit).ker ≤ G :=
  le_trans reducedBurauCol_ker_le_H H_le_G

private lemma matB_pow_col0 (k : ℕ) :
    (matB ^ k) 0 0 = (-T (-1)) ^ k ∧ (matB ^ k) 1 0 = 0 ∧ (matB ^ k) 2 0 = 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hb00 : matB 0 0 = -T (-1) := by rw [matB_def, mat3x3_00]
    have hb10 : matB 1 0 = 0 := by rw [matB_def, mat3x3_10]
    have hb20 : matB 2 0 = 0 := by rw [matB_def, mat3x3_20]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hb00, hb10, hb20, ih.1]
      simp [pow_succ]
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hb00, hb10, hb20, ih.2.1]
      simp
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, hb00, hb10, hb20, ih.2.2]
      simp

/-- No non-zero power `β^n` (`n ≠ 0`) lies in the reduced Burau kernel. -/
theorem beta_zpow_not_mem_burauKernel {n : ℤ} (hn : n ≠ 0) :
    beta ^ n ∉ burauKernel := by
  intro hmem
  have hpos : ∃ k : ℕ, k ≠ 0 ∧ beta ^ k ∈ burauKernel := by
    cases le_or_gt 0 n with
    | inl hnn =>
      refine ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
      have hcast : ((n.natAbs : ℤ)) = n := Int.natAbs_of_nonneg hnn
      rwa [← zpow_natCast, hcast]
    | inr hneg =>
      refine ⟨n.natAbs, Int.natAbs_ne_zero.mpr hn, ?_⟩
      have hcast : ((n.natAbs : ℤ)) = -n := Int.ofNat_natAbs_of_nonpos hneg.le
      rw [← zpow_natCast, hcast, zpow_neg]
      exact inv_mem hmem
  obtain ⟨k, hk0, hbk⟩ := hpos
  rw [mem_burauKernel_iff, rhoMatrix_pow, rhoMatrix_beta] at hbk
  have h00 : (-T (-1)) ^ k = (1 : ℤ[T;T⁻¹]) := by
    have h := congrFun (congrFun hbk 0) 0
    rw [(matB_pow_col0 k).1, Matrix.one_apply_eq] at h
    exact h
  let eval2 : ℤ[T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)
  have hq : (-((2 : ℚ)⁻¹)) ^ k = 1 := by
    have hev := congrArg eval2 h00
    rw [map_pow, map_neg, map_one] at hev
    have ht : eval2 (T (-1)) = (2 : ℚ)⁻¹ := by
      simp [eval2, LaurentPolynomial.eval₂_T]
    rwa [ht] at hev
  have habs : ((2 : ℚ)⁻¹) ^ k = 1 := by
    have h := congrArg abs hq
    simpa [abs_pow] using h
  have hpow2 : (2 : ℚ) ^ k = 1 := by
    rw [inv_pow, inv_eq_one] at habs
    exact habs
  have hlt : (1 : ℚ) < (2 : ℚ) ^ k := one_lt_pow₀ (by norm_num) hk0
  linarith

/-! ### 2. Free-Group Word Reduction and Conjugacy Normalization -/

private lemma freeGroup_mk_singleton_true (a : Fin 2) :
    FreeGroup.mk [(a, true)] = FreeGroup.of a := rfl

private lemma freeGroup_mk_singleton_false (a : Fin 2) :
    FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
  apply FreeGroup.toWord_injective
  rw [FreeGroup.toWord_mk, FreeGroup.reduce_singleton, FreeGroup.toWord_inv, FreeGroup.toWord_of]
  rfl

private lemma mk_replicate_fin2 (k : ℕ) (b : Bool) :
    FreeGroup.mk (List.replicate k ((1 : Fin 2), b)) =
      FreeGroup.of 1 ^ (if b then (k : ℤ) else -(k : ℤ)) := by
  induction k with
  | zero =>
    simp [FreeGroup.one_eq_mk]
  | succ k ih =>
    have hrep : List.replicate (k + 1) ((1 : Fin 2), b) =
        [((1 : Fin 2), b)] ++ List.replicate k ((1 : Fin 2), b) := rfl
    have hmul : FreeGroup.mk ([((1 : Fin 2), b)] ++ List.replicate k ((1 : Fin 2), b)) =
        FreeGroup.mk [((1 : Fin 2), b)] * FreeGroup.mk (List.replicate k ((1 : Fin 2), b)) := rfl
    rw [hrep, hmul, ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [freeGroup_mk_singleton_false, Nat.cast_add, Nat.cast_one, neg_add, zpow_add,
        zpow_neg_one]
      group
    · simp only [↓reduceIte]
      rw [freeGroup_mk_singleton_true, Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1,
        zpow_add, zpow_one]

private lemma isReduced_all_fst_one_eq_replicate {L : List (Fin 2 × Bool)}
    (hred : FreeGroup.IsReduced L) (h1 : ∀ p ∈ L, p.1 = 1) :
    ∃ b : Bool, L = List.replicate L.length ((1 : Fin 2), b) := by
  induction L with
  | nil => exact ⟨true, rfl⟩
  | cons p L' ih =>
    cases L' with
    | nil =>
      have hp : p = (1, p.2) := Prod.ext (h1 p (by simp)) rfl
      refine ⟨p.2, ?_⟩
      rw [List.length_singleton, List.replicate_one, hp]
    | cons q L'' =>
      have ⟨hpq, hred'⟩ := FreeGroup.isReduced_cons_cons.mp hred
      have hp1 : p.1 = 1 := h1 p (by simp)
      have hq1 : q.1 = 1 := h1 q (by simp)
      have hb : p.2 = q.2 := hpq (hp1.trans hq1.symm)
      obtain ⟨b, hrep⟩ := ih hred' (fun r hr ↦ h1 r (by simp [hr]))
      have hqb : q = (1, b) := by
        have hhead := congrArg List.head? hrep
        simp only [List.head?_cons, List.length_cons, List.replicate_succ, Option.some.injEq]
          at hhead
        exact hhead
      have hpb : p = (1, b) := by
        apply Prod.ext hp1
        rw [hb, hqb]
      refine ⟨b, ?_⟩
      rw [List.length_cons, List.replicate_succ, ← hrep, hpb]

private lemma all_fst_one_eq_zpowers {L : List (Fin 2 × Bool)}
    (hred : FreeGroup.IsReduced L) (h1 : ∀ p ∈ L, p.1 = 1) :
    FreeGroup.mk L ∈ Subgroup.zpowers (FreeGroup.of 1) := by
  obtain ⟨b, hrep⟩ := isReduced_all_fst_one_eq_replicate hred h1
  have hmk : FreeGroup.mk L = FreeGroup.mk (List.replicate L.length ((1 : Fin 2), b)) :=
    congrArg FreeGroup.mk hrep
  rw [hmk, mk_replicate_fin2 L.length b]
  exact Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩

private lemma isReduced_replicate_fin2 (k : ℕ) (b : Bool) :
    FreeGroup.IsReduced (List.replicate k ((1 : Fin 2), b)) :=
  FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_replicate k ((1 : Fin 2), b))

private lemma isReduced_replicate_append {k : ℕ} {b : Bool} {M : List (Fin 2 × Bool)}
    (hM : M ≠ []) (hred : FreeGroup.IsReduced M) (hhead : (M.head hM).1 = 0) :
    FreeGroup.IsReduced (List.replicate k ((1 : Fin 2), b) ++ M) := by
  induction k with
  | zero => simpa using hred
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases k with
    | zero =>
      cases M with
      | nil => exact absurd rfl hM
      | cons y ys =>
        rw [List.replicate_zero, List.nil_append, FreeGroup.isReduced_cons_cons]
        refine ⟨fun h1 ↦ ?_, hred⟩
        rw [List.head_cons] at hhead
        rw [hhead] at h1
        simp at h1
    | succ k' =>
      rw [List.replicate_succ, List.cons_append, FreeGroup.isReduced_cons_cons]
      refine ⟨fun _ ↦ rfl, ?_⟩
      rwa [← List.cons_append, ← List.replicate_succ]

private lemma isReduced_append_replicate {M : List (Fin 2 × Bool)} {k : ℕ} {b : Bool}
    (hM : M ≠ []) (hred : FreeGroup.IsReduced M) (hlast : (M.getLast hM).1 = 0) :
    FreeGroup.IsReduced (M ++ List.replicate k ((1 : Fin 2), b)) := by
  induction M with
  | nil => exact absurd rfl hM
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [List.singleton_append]
      cases k with
      | zero => exact FreeGroup.IsReduced.singleton
      | succ k' =>
        rw [List.replicate_succ, FreeGroup.isReduced_cons_cons]
        refine ⟨fun h1 ↦ ?_, ?_⟩
        · rw [List.getLast_singleton] at hlast
          rw [hlast] at h1
          simp at h1
        · rw [← List.replicate_succ]
          exact isReduced_replicate_fin2 (k' + 1) b
    | cons y ys =>
      have ⟨hxy, hred'⟩ := FreeGroup.isReduced_cons_cons.mp hred
      rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons]
      refine ⟨hxy, ?_⟩
      rw [← List.cons_append]
      refine ih (List.cons_ne_nil y ys) hred' ?_
      simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hlast

private lemma fin2_ne_one_eq_zero {i : Fin 2} (hi : i ≠ 1) : i = 0 := by
  fin_cases i
  · rfl
  · exact absurd rfl hi

private lemma mem_takeWhile_pred {α : Type*} (p : α → Bool) (L : List α) {a : α}
    (ha : a ∈ L.takeWhile p) : p a = true := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.takeWhile_cons] at ha
    split at ha
    · rename_i hpx
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact hpx
      · exact ih hxs
    · simp at ha

private lemma getLast_reverse_eq_head {α : Type*} {L : List α} (hL : L ≠ [])
    (hLr : L.reverse ≠ []) : L.reverse.getLast hLr = L.head hL := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x xs => simp

private lemma freeGroup_exists_conj_reduced_word {w₀ : FreeGroup (Fin 2)}
    (hw₀ : w₀ ∉ Subgroup.zpowers (FreeGroup.of 1)) :
    ∃ (N : ℤ) (W : List (Fin 2 × Bool)) (hW : W ≠ []),
      FreeGroup.IsReduced W ∧ W.head hW = (1, false) ∧ W.getLast hW = (1, true) ∧
        3 ≤ W.length ∧ FreeGroup.mk W = (FreeGroup.of 1) ^ (-N) * w₀ * (FreeGroup.of 1) ^ N := by
  let L := w₀.toWord
  have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hhas0 : ∃ q ∈ L, q.1 = 0 := by
    by_contra hnone
    push Not at hnone
    have hall1 : ∀ q ∈ L, q.1 = 1 := fun ⟨i, b⟩ hq ↦ by
      fin_cases i
      · exact absurd rfl (hnone (0, b) hq)
      · rfl
    have hmem : w₀ ∈ Subgroup.zpowers (FreeGroup.of 1) := by
      rw [← FreeGroup.mk_toWord (x := w₀)]
      exact all_fst_one_eq_zpowers hL_red hall1
    exact hw₀ hmem
  let p : Fin 2 × Bool → Bool := fun q ↦ decide (q.1 = 1)
  let P₁ := L.takeWhile p
  let L₁ := L.dropWhile p
  have hPL : P₁ ++ L₁ = L := List.takeWhile_append_dropWhile
  have hP₁ : ∀ q ∈ P₁, q.1 = 1 := fun q hq ↦
    of_decide_eq_true (mem_takeWhile_pred p L hq)
  have hL₁_ne : L₁ ≠ [] := by
    obtain ⟨q₀, hq₀L, hq₀⟩ := hhas0
    have hnot : q₀ ∉ P₁ := fun hmem ↦ by
      have := hP₁ q₀ hmem
      rw [hq₀] at this
      exact absurd this (by decide)
    rw [← hPL, List.mem_append] at hq₀L
    rcases hq₀L with h | h
    · exact absurd h hnot
    · exact List.ne_nil_of_mem h
  have hL₁_head : (L₁.head hL₁_ne).1 = 0 := by
    have hfalse : p (L₁.head hL₁_ne) = false := List.head_dropWhile_not p hL₁_ne
    exact fin2_ne_one_eq_zero (of_decide_eq_false hfalse)
  let P₂' := L₁.reverse.takeWhile p
  let M' := L₁.reverse.dropWhile p
  let M := M'.reverse
  let P₂ := P₂'.reverse
  have hMP₂ : M ++ P₂ = L₁ := by
    have hrev := congrArg List.reverse (List.takeWhile_append_dropWhile (p := p) (l := L₁.reverse))
    rw [List.reverse_append, List.reverse_reverse] at hrev
    exact hrev
  have hP₂ : ∀ q ∈ P₂, q.1 = 1 := fun q hq ↦ by
    have hq' : q ∈ P₂' := List.mem_reverse.mp hq
    exact of_decide_eq_true (mem_takeWhile_pred p L₁.reverse hq')
  have hM_ne : M ≠ [] := by
    have hnot : L₁.head hL₁_ne ∉ P₂ := fun hmem ↦ by
      have := hP₂ _ hmem
      rw [hL₁_head] at this
      exact absurd this (by decide)
    have hmem : L₁.head hL₁_ne ∈ M ++ P₂ := by
      rw [hMP₂]
      exact List.head_mem hL₁_ne
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · exact List.ne_nil_of_mem h
    · exact absurd h hnot
  have hM'_ne : M' ≠ [] := by
    intro heq
    apply hM_ne
    simp [M, heq]
  have hM_head : (M.head hM_ne).1 = 0 := by
    have hhead?_eq : M.head? = L₁.head? := by
      conv_rhs => rw [← hMP₂]
      exact (List.head?_append_of_ne_nil M hM_ne).symm
    rw [List.head?_eq_some_head hM_ne, List.head?_eq_some_head hL₁_ne, Option.some.injEq]
      at hhead?_eq
    rw [hhead?_eq, hL₁_head]
  have hM_last : (M.getLast hM_ne).1 = 0 := by
    have hlast_eq : M.getLast hM_ne = M'.head hM'_ne := getLast_reverse_eq_head hM'_ne hM_ne
    have hfalse : p (M'.head hM'_ne) = false := List.head_dropWhile_not p hM'_ne
    rw [hlast_eq]
    exact fin2_ne_one_eq_zero (of_decide_eq_false hfalse)
  have hP₁_red : FreeGroup.IsReduced P₁ :=
    hL_red.infix (by rw [← hPL]; exact List.infix_append_left)
  have hM_red : FreeGroup.IsReduced M := by
    have hinf : M <:+: L := ⟨P₁, P₂, by rw [← hPL, ← hMP₂, List.append_assoc]⟩
    exact hL_red.infix hinf
  have hP₂_red : FreeGroup.IsReduced P₂ := by
    have hinf : P₂ <:+: L := by
      rw [← hPL, ← hMP₂, ← List.append_assoc]
      exact List.infix_append_right
    exact hL_red.infix hinf
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (all_fst_one_eq_zpowers hP₁_red hP₁)
  obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp (all_fst_one_eq_zpowers hP₂_red hP₂)
  have hw₀_eq : w₀ = FreeGroup.of 1 ^ a * FreeGroup.mk M * FreeGroup.of 1 ^ c := by
    have hmk : FreeGroup.mk L = FreeGroup.mk P₁ * FreeGroup.mk M * FreeGroup.mk P₂ := by
      have hL_eq : L = (P₁ ++ M) ++ P₂ := by rw [← hPL, ← hMP₂, List.append_assoc]
      rw [hL_eq]
      rfl
    rw [← FreeGroup.mk_toWord (x := w₀)]
    change FreeGroup.mk L = _
    rw [hmk, ha, hc]
  let N : ℤ := max (a + 1) (1 - c)
  have haN : 1 ≤ N - a := by omega
  have hcN : 1 ≤ c + N := by omega
  let k₁ : ℕ := (N - a).toNat
  let k₂ : ℕ := (c + N).toNat
  have hk₁_pos : 1 ≤ k₁ := by omega
  have hk₂_pos : 1 ≤ k₂ := by omega
  have hk₁_int : -(k₁ : ℤ) = a - N := by omega
  have hk₂_int : (k₂ : ℤ) = c + N := by omega
  let W : List (Fin 2 × Bool) :=
    List.replicate k₁ ((1 : Fin 2), false) ++ M ++ List.replicate k₂ ((1 : Fin 2), true)
  have hW_ne : W ≠ [] := by
    intro h
    have hlen : W.length = 0 := by rw [h]; rfl
    simp [W] at hlen
    omega
  refine ⟨N, W, hW_ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact FreeGroup.IsReduced.append_overlap
      (isReduced_replicate_append hM_ne hM_red hM_head)
      (isReduced_append_replicate hM_ne hM_red hM_last)
      hM_ne
  · obtain ⟨k₁', hk₁'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
    have hW_cons : W = ((1 : Fin 2), false) :: (List.replicate k₁' ((1 : Fin 2), false) ++
        M ++ List.replicate k₂ ((1 : Fin 2), true)) := by
      simp only [W, hk₁', List.replicate_succ, List.cons_append]
    have hheadW : W.head? = some ((1 : Fin 2), false) := by
      rw [hW_cons, List.head?_cons]
    rwa [List.head?_eq_some_head hW_ne, Option.some.injEq] at hheadW
  · obtain ⟨k₂', hk₂'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    have hW_snoc : W = (List.replicate k₁ ((1 : Fin 2), false) ++ M ++
        List.replicate k₂' ((1 : Fin 2), true)) ++ [((1 : Fin 2), true)] := by
      simp only [W, hk₂', List.replicate_succ', List.append_assoc]
    have hne' : (List.replicate k₁ ((1 : Fin 2), false) ++ M ++
        List.replicate k₂' ((1 : Fin 2), true)) ++ [((1 : Fin 2), true)] ≠ [] := by simp
    have hlast1 : W.getLast hW_ne = ((List.replicate k₁ ((1 : Fin 2), false) ++ M ++
        List.replicate k₂' ((1 : Fin 2), true)) ++ [((1 : Fin 2), true)]).getLast hne' := by
      congr 1
    rw [hlast1, List.getLast_append_singleton]
  · have hMlen : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    simp only [W, List.length_append, List.length_replicate]
    omega
  · have hmul : FreeGroup.mk W =
        FreeGroup.mk (List.replicate k₁ ((1 : Fin 2), false)) * FreeGroup.mk M *
          FreeGroup.mk (List.replicate k₂ ((1 : Fin 2), true)) := rfl
    rw [hmul, mk_replicate_fin2, mk_replicate_fin2]
    simp only [Bool.false_eq_true, ↓reduceIte, hk₁_int, hk₂_int, hw₀_eq]
    have hL : FreeGroup.of (1 : Fin 2) ^ (a - N) =
        FreeGroup.of (1 : Fin 2) ^ (-N) * FreeGroup.of (1 : Fin 2) ^ a := by
      rw [← zpow_add, show (-N + a : ℤ) = a - N from by ring]
    have hR : FreeGroup.of (1 : Fin 2) ^ (c + N) =
        FreeGroup.of (1 : Fin 2) ^ c * FreeGroup.of (1 : Fin 2) ^ N :=
      zpow_add (FreeGroup.of (1 : Fin 2)) c N
    change FreeGroup.of (1 : Fin 2) ^ (a - N) * FreeGroup.mk M *
        FreeGroup.of (1 : Fin 2) ^ (c + N) =
      FreeGroup.of (1 : Fin 2) ^ (-N) *
        (FreeGroup.of (1 : Fin 2) ^ a * FreeGroup.mk M * FreeGroup.of (1 : Fin 2) ^ c) *
        FreeGroup.of (1 : Fin 2) ^ N
    rw [hL, hR]
    group

/-! ### 3. Letter Substitution and Normal-Form Theorem (Theorem `2.3`) -/

private def pExp : Fin 2 × Bool → ℤ
  | (1, false) => 2
  | (1, true) => 0
  | (0, true) => -1
  | (0, false) => 1

private def qExp : Fin 2 × Bool → ℤ
  | (1, false) => 0
  | (1, true) => 2
  | (0, true) => 3
  | (0, false) => 1

private lemma theta_inv_mul_delta : theta ^ (-1 : ℤ) * delta = delta⁻¹ := by
  rw [zpow_neg_one, ← delta_sq_eq_theta, sq]
  group

private lemma theta_zpow_comm (m : ℤ) (x : BraidGroup 4) :
    x * theta ^ m = theta ^ m * x := by
  have hm : theta ^ m ∈ Subgroup.center (BraidGroup 4) := by
    rw [← Z_def]
    exact zpow_mem theta_mem_Z m
  exact Subgroup.mem_center_iff.mp hm x

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma alphaBetaHom_mk_singleton (x : Fin 2 × Bool) :
    alphaBetaHom (FreeGroup.mk [x]) =
      theta ^ (-1 : ℤ) * tau ^ (pExp x) * delta * tau ^ (qExp x) := by
  rcases x with ⟨i, b⟩
  rcases fin2_cases i with rfl | rfl <;> cases b
  · rw [freeGroup_mk_singleton_false, map_inv, alphaBetaHom_of_zero,
      alpha_inv_eq_tau_delta_inv_tau, pExp, qExp, ← theta_inv_mul_delta]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, zpow_natCast, pow_one]
    have hc := theta_zpow_comm (-1) tau
    calc
      tau * (theta ^ (-1 : ℤ) * delta) * tau
          = (tau * theta ^ (-1 : ℤ)) * delta * tau := by group
      _ = (theta ^ (-1 : ℤ) * tau) * delta * tau := by rw [hc]
      _ = theta ^ (-1 : ℤ) * tau * delta * tau := by group
  · rw [freeGroup_mk_singleton_true, alphaBetaHom_of_zero,
      alpha_eq_tau_inv_delta_inv_tau_cube, pExp, qExp, ← theta_inv_mul_delta]
    have ht_inv : tau ^ (-1 : ℤ) = tau⁻¹ := zpow_neg_one tau
    have ht3 : tau ^ (3 : ℤ) = tau ^ 3 := rfl
    rw [ht_inv, ht3]
    have hc := theta_zpow_comm (-1) tau⁻¹
    calc
      tau⁻¹ * (theta ^ (-1 : ℤ) * delta) * tau ^ 3
          = (tau⁻¹ * theta ^ (-1 : ℤ)) * delta * tau ^ 3 := by group
      _ = (theta ^ (-1 : ℤ) * tau⁻¹) * delta * tau ^ 3 := by rw [hc]
      _ = theta ^ (-1 : ℤ) * tau⁻¹ * delta * tau ^ 3 := by group
  · rw [freeGroup_mk_singleton_false, map_inv, alphaBetaHom_of_one,
      beta_inv_eq_tau_sq_delta_inv, pExp, qExp, ← theta_inv_mul_delta]
    rw [zpow_zero, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hc := theta_zpow_comm (-1) (tau ^ 2)
    calc
      tau ^ 2 * (theta ^ (-1 : ℤ) * delta)
          = (tau ^ 2 * theta ^ (-1 : ℤ)) * delta := by group
      _ = (theta ^ (-1 : ℤ) * tau ^ 2) * delta := by rw [hc]
      _ = theta ^ (-1 : ℤ) * tau ^ 2 * delta := by group
  · rw [freeGroup_mk_singleton_true, alphaBetaHom_of_one,
      beta_eq_delta_inv_mul_tau_sq, pExp, qExp, ← theta_inv_mul_delta]
    rw [zpow_zero, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

private lemma qExp_add_pExp_of_reduced {x y : Fin 2 × Bool} (h : x.1 = y.1 → x.2 = y.2) :
    ∃ (d : ℤ) (j : Fin 3), qExp x + pExp y = 4 * d + ((j.val + 1 : ℕ) : ℤ) := by
  rcases x with ⟨ix, bx⟩
  rcases y with ⟨iy, by_⟩
  rcases fin2_cases ix with rfl | rfl <;>
    rcases fin2_cases iy with rfl | rfl <;>
    cases bx <;> cases by_ <;>
    first
      | exact absurd (h rfl) (by decide)
      | exact ⟨0, 0, rfl⟩
      | exact ⟨0, 1, rfl⟩
      | exact ⟨0, 2, rfl⟩
      | exact ⟨1, 0, rfl⟩
      | exact ⟨-1, 2, rfl⟩

private lemma tau_pow_four_mul_add (d : ℤ) (k : ℕ) :
    tau ^ (4 * d + (k : ℤ)) = theta ^ d * tau ^ k := by
  have h4 : tau ^ (4 : ℤ) = theta := by
    change tau ^ ((4 : ℕ) : ℤ) = theta
    rw [zpow_natCast, tau_pow_four_eq_theta]
  rw [zpow_add, zpow_mul, h4, zpow_natCast]

private lemma alphaBetaHom_mk_reduced_cons (x : Fin 2 × Bool) (L : List (Fin 2 × Bool))
    (hred : FreeGroup.IsReduced (x :: L)) :
    ∃ (m : ℤ) (is : List (Fin 3)), is.length = L.length ∧
      alphaBetaHom (FreeGroup.mk (x :: L)) =
        theta ^ m * tau ^ (pExp x) * delta *
          (is.map fun j ↦ tau ^ (j.val + 1) * delta).prod *
          tau ^ (qExp ((x :: L).getLast (List.cons_ne_nil x L))) := by
  induction L generalizing x with
  | nil =>
    refine ⟨-1, [], rfl, ?_⟩
    simpa using alphaBetaHom_mk_singleton x
  | cons y L' ih =>
    have ⟨hxy, hred'⟩ := FreeGroup.isReduced_cons_cons.mp hred
    obtain ⟨m', is', his_len, h_ih⟩ := ih y hred'
    obtain ⟨d, j, hqj⟩ := qExp_add_pExp_of_reduced hxy
    have hmul : FreeGroup.mk (x :: y :: L') =
        FreeGroup.mk [x] * FreeGroup.mk (y :: L') := rfl
    have h_split : alphaBetaHom (FreeGroup.mk (x :: y :: L')) =
        alphaBetaHom (FreeGroup.mk [x]) * alphaBetaHom (FreeGroup.mk (y :: L')) := by
      rw [hmul, map_mul]
    have hc1 := theta_zpow_comm m' (tau ^ (pExp x) * delta)
    have hc2 := theta_zpow_comm m' (tau ^ (qExp x))
    have hc3 := theta_zpow_comm d (tau ^ (pExp x) * delta)
    refine ⟨-1 + m' + d, j :: is', by simp [his_len], ?_⟩
    rw [h_split, alphaBetaHom_mk_singleton, h_ih]
    have hlast : (x :: y :: L').getLast (List.cons_ne_nil x (y :: L')) =
        (y :: L').getLast (List.cons_ne_nil y L') := rfl
    rw [hlast]
    calc
      (theta ^ (-1 : ℤ) * tau ^ (pExp x) * delta * tau ^ (qExp x)) *
          (theta ^ m' * tau ^ (pExp y) * delta *
            (is'.map fun k ↦ tau ^ (k.val + 1) * delta).prod *
            tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))))
          = theta ^ (-1 : ℤ) * (tau ^ (pExp x) * delta) *
              ((tau ^ (qExp x) * theta ^ m') * tau ^ (pExp y)) * delta *
              (is'.map fun k ↦ tau ^ (k.val + 1) * delta).prod *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by group
      _ = theta ^ (-1 : ℤ) * (tau ^ (pExp x) * delta) *
              ((theta ^ m' * tau ^ (qExp x)) * tau ^ (pExp y)) * delta *
              (is'.map fun k ↦ tau ^ (k.val + 1) * delta).prod *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by rw [hc2]
      _ = theta ^ (-1 : ℤ) * ((tau ^ (pExp x) * delta) * theta ^ m') *
              (tau ^ (qExp x) * tau ^ (pExp y)) * delta *
              (is'.map fun k ↦ tau ^ (k.val + 1) * delta).prod *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by group
      _ = theta ^ (-1 : ℤ) * (theta ^ m' * (tau ^ (pExp x) * delta)) *
              tau ^ (qExp x + pExp y) * delta *
              (is'.map fun k ↦ tau ^ (k.val + 1) * delta).prod *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by
            rw [hc1, ← zpow_add]
      _ = (theta ^ (-1 : ℤ) * theta ^ m') * ((tau ^ (pExp x) * delta) * theta ^ d) *
              (tau ^ (j.val + 1) * delta *
                (is'.map fun k ↦ tau ^ (k.val + 1) * delta).prod) *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by
            rw [hqj, tau_pow_four_mul_add]; group
      _ = (theta ^ (-1 : ℤ) * theta ^ m' * theta ^ d) * tau ^ (pExp x) * delta *
              ((j :: is').map fun k ↦ tau ^ (k.val + 1) * delta).prod *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by
            rw [hc3, List.map_cons, List.prod_cons]; group
      _ = theta ^ (-1 + m' + d) * tau ^ (pExp x) * delta *
              ((j :: is').map fun k ↦ tau ^ (k.val + 1) * delta).prod *
              tau ^ (qExp ((y :: L').getLast (List.cons_ne_nil y L'))) := by
            rw [← zpow_add, ← zpow_add]

/-- **Theorem `2.3` (normal-form part)**: if `burauKernel` is non-trivial, then there exists a
non-identity kernel element `ω ∈ burauKernel` of the form `normalFormBraid m is` (`15`) with
`2 ≤ is.length`. -/
theorem theorem_2_3_normal_form (hne : burauKernel ≠ ⊥) :
    ∃ ω ∈ burauKernel, ω ≠ 1 ∧
      ∃ (m : ℤ) (is : List (Fin 3)), 2 ≤ is.length ∧ ω = normalFormBraid m is := by
  have hex : ∃ ω₀ ∈ burauKernel, ω₀ ≠ 1 := by
    by_contra h
    push Not at h
    apply hne
    rw [eq_bot_iff]
    intro x hx
    exact h x hx
  obtain ⟨ω₀, hω₀_ker, hω₀_ne⟩ := hex
  have hω₀_H : ω₀ ∈ H := burauKernel_le_H hω₀_ker
  rw [← alphaBetaHom_range] at hω₀_H
  obtain ⟨w₀, hw₀⟩ := hω₀_H
  have hw₀_not_zp : w₀ ∉ Subgroup.zpowers (FreeGroup.of 1) := by
    rintro ⟨n, hn⟩
    by_cases hn0 : n = 0
    · dsimp only at hn
      rw [hn0, zpow_zero] at hn
      apply hω₀_ne
      rw [← hw₀, ← hn, map_one]
    · have hmem : beta ^ n ∈ burauKernel := by
        have heq : beta ^ n = ω₀ := by
          rw [← hw₀, ← hn, map_zpow, alphaBetaHom_of_one]
        rwa [heq]
      exact beta_zpow_not_mem_burauKernel hn0 hmem
  obtain ⟨N, W, hW, hred, hhead, hlast, hlen, hmk⟩ :=
    freeGroup_exists_conj_reduced_word hw₀_not_zp
  cases W with
  | nil => exact absurd rfl hW
  | cons x L =>
    obtain ⟨m, is, his_len, hnf⟩ := alphaBetaHom_mk_reduced_cons x L hred
    have hp_x : pExp x = 2 := by
      have hx : x = (1, false) := hhead
      rw [hx]
      rfl
    have hq_last : qExp ((x :: L).getLast (List.cons_ne_nil x L)) = 2 := by
      rw [hlast]
      rfl
    have hnf_eq : alphaBetaHom (FreeGroup.mk (x :: L)) = normalFormBraid m is := by
      rw [hnf, hp_x, hq_last, normalFormBraid_def]
      norm_cast
    have hconj : alphaBetaHom (FreeGroup.mk (x :: L)) =
        beta ^ (-N) * ω₀ * beta ^ N := by
      rw [hmk, map_mul, map_mul, map_zpow, map_zpow, alphaBetaHom_of_one, hw₀]
    have hω_ker : normalFormBraid m is ∈ burauKernel := by
      rw [← hnf_eq, hconj, burauKernel_def]
      rw [burauKernel_def] at hω₀_ker
      have hnorm : burauLeftRep.ker.Normal := MonoidHom.normal_ker burauLeftRep
      have h1 := hnorm.conj_mem ω₀ hω₀_ker (beta ^ (-N))
      simpa [zpow_neg] using h1
    refine ⟨normalFormBraid m is, hω_ker, normalFormBraid_ne_one m is, m, is, ?_, rfl⟩
    simp only [List.length_cons] at hlen
    omega

/-- **Theorem `2.3` (``)**: the reduced Burau kernel `K` is contained in
`G = ⟨τ, Δ⟩`, and if `K ≠ ⊥` then `K` contains a non-identity element of the normal form `(15)`. -/
theorem theorem_2_3 :
    burauKernel ≤ G ∧
      (burauKernel ≠ ⊥ →
        ∃ ω ∈ burauKernel, ω ≠ 1 ∧
          ∃ (m : ℤ) (is : List (Fin 3)), 2 ≤ is.length ∧ ω = normalFormBraid m is) :=
  ⟨theorem_2_3_kernel_le_G, theorem_2_3_normal_form⟩

/-! ### 4. Matrix Evaluation of Normal Forms and Faithfulness Criterion (Corollary `2.4`) -/

private lemma rhoMatrix_prod_normalForm_aux (L : List (Fin 3)) :
    rhoMatrix (L.map fun j ↦ tau ^ (j.val + 1) * delta).prod =
      (L.reverse.map fun j ↦ matD * matTBar ^ (j.val + 1)).prod := by
  induction L with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, rhoMatrix_mul, ih, rhoMatrix_mul, rhoMatrix_delta,
      rhoMatrix_pow, rhoMatrix_tau, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

private lemma prod_matD_mul_matTBar_mul_matD (M : List (Fin 3)) :
    (M.map fun j ↦ matD * matTBar ^ (j.val + 1)).prod * matD =
      matD * (M.map fun j ↦ matTBar ^ (j.val + 1) * matD).prod := by
  induction M with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih]

/-- Evaluating `rhoMatrix` on a normal-form braid `normalFormBraid m is` yields the reversed
normal-form matrix product `normalFormMatrix m is.reverse`. -/
theorem rhoMatrix_normalFormBraid (m : ℤ) (is : List (Fin 3)) :
    rhoMatrix (normalFormBraid m is) = normalFormMatrix m is.reverse := by
  have hbraid : normalFormBraid m is =
      theta ^ m * (tau ^ 2 * delta * (is.map fun j ↦ tau ^ (j.val + 1) * delta).prod *
        tau ^ 2) := by
    rw [normalFormBraid_def]
    group
  rw [hbraid, rhoMatrix_mul, rhoMatrix_theta_zpow, Matrix.mul_smul, Matrix.mul_one,
    rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_mul, rhoMatrix_pow, rhoMatrix_tau,
    rhoMatrix_prod_normalForm_aux, rhoMatrix_delta,
    ← Matrix.mul_assoc _ matD (matTBar ^ 2), prod_matD_mul_matTBar_mul_matD, normalFormMatrix_def]
  simp only [Matrix.mul_assoc]

/-- Injectivity of the left-multiplication representation `burauLeftRep` is equivalent to
injectivity of `rhoPaper`. -/
theorem injective_burauLeftRep_iff_rhoPaper :
    Function.Injective burauLeftRep ↔ Function.Injective rhoPaper := by
  constructor
  · intro h a b hab
    apply h
    apply MulOpposite.unop_injective
    rw [← rhoPaper_def, ← rhoPaper_def]
    exact hab
  · intro h a b hab
    apply h
    rw [rhoPaper_def, rhoPaper_def, hab]

/-- Injectivity of `burauLeftRep` is equivalent to injectivity of
`TauCeti.KnotTheory.reducedBurauCol 4 tUnit`. -/
theorem injective_burauLeftRep_iff_reducedBurauCol :
    Function.Injective burauLeftRep ↔ Function.Injective (reducedBurauCol 4 tUnit) := by
  rw [injective_burauLeftRep_iff_rhoPaper]
  constructor
  · intro h a b hab
    apply (wordRevUnop_bijective 4).injective
    apply h
    rw [rhoPaper_eq_reducedBurauCol_wordRevUnop, rhoPaper_eq_reducedBurauCol_wordRevUnop,
      wordRevUnop_wordRevUnop, wordRevUnop_wordRevUnop]
    exact hab
  · intro h a b hab
    apply (wordRevUnop_bijective 4).injective
    apply h
    simpa [rhoPaper_eq_reducedBurauCol_wordRevUnop] using hab

/-- **Corollary `2.4` (``)**: the 4-strand reduced Burau representation is faithful
if and only if no normal-form matrix product `normalFormMatrix m is` (`16`) is the identity
matrix. -/
theorem corollary_2_4 :
    Function.Injective burauLeftRep ↔
      ∀ (m : ℤ) (is : List (Fin 3)), normalFormMatrix m is ≠ 1 := by
  constructor
  · intro hinj m is h1
    have hker : normalFormBraid m is.reverse ∈ burauKernel := by
      rw [mem_burauKernel_iff, rhoMatrix_normalFormBraid, List.reverse_reverse]
      exact h1
    have hbot : normalFormBraid m is.reverse = 1 := by
      have hkbot : burauKernel = ⊥ := by
        rw [burauKernel_def]
        exact (MonoidHom.ker_eq_bot_iff burauLeftRep).mpr hinj
      rw [hkbot, Subgroup.mem_bot] at hker
      exact hker
    exact normalFormBraid_ne_one m is.reverse hbot
  · intro hne
    rw [← MonoidHom.ker_eq_bot_iff, ← burauKernel_def]
    by_contra hk
    obtain ⟨ω, hω_ker, _, m, is, _, rfl⟩ := theorem_2_3_normal_form hk
    rw [mem_burauKernel_iff, rhoMatrix_normalFormBraid] at hω_ker
    exact hne m is.reverse hω_ker

/-- Variant of **Corollary `2.4`** restricted to non-empty index lists `is ≠ []`. -/
theorem corollary_2_4_nonempty :
    Function.Injective burauLeftRep ↔
      ∀ (m : ℤ) (is : List (Fin 3)), is ≠ [] → normalFormMatrix m is ≠ 1 := by
  constructor
  · intro hinj m is _
    exact (corollary_2_4.mp hinj) m is
  · intro hne
    rw [← MonoidHom.ker_eq_bot_iff, ← burauKernel_def]
    by_contra hk
    obtain ⟨ω, hω_ker, _, m, is, hlen, rfl⟩ := theorem_2_3_normal_form hk
    have hne_rev : is.reverse ≠ [] := by
      intro hrev
      have hlen0 := congrArg List.length hrev
      simp only [List.length_nil, List.length_reverse] at hlen0
      omega
    rw [mem_burauKernel_iff, rhoMatrix_normalFormBraid] at hω_ker
    exact hne m is.reverse hne_rev hω_ker

/-- **Corollary `2.4`** expressed directly in terms of `TauCeti.KnotTheory.reducedBurauCol`. -/
theorem corollary_2_4_reducedBurauCol :
    Function.Injective (reducedBurauCol 4 tUnit) ↔
      ∀ (m : ℤ) (is : List (Fin 3)), normalFormMatrix m is ≠ 1 := by
  rw [← injective_burauLeftRep_iff_reducedBurauCol]
  exact corollary_2_4

/-! ### 5. Non-Vacuity Witnesses -/

private def evOne : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

@[simp]
private lemma evOne_T (n : ℤ) : evOne (LaurentPolynomial.T n) = 1 := by
  simp [evOne, LaurentPolynomial.eval₂_T]

private lemma evOne_matTBar :
    matTBar.map evOne = mat3x3 (-1 : ℤ) 1 0 (-1) 0 1 (-1) 0 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matTBar_def]

private lemma evOne_matD :
    matD.map evOne = mat3x3 (0 : ℤ) 0 (-1) 0 (-1) 0 (-1) 0 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matD_def]

private lemma mat3x3_int_mul (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℤ) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 *
        mat3x3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
      mat3x3
        (a00 * b00 + a01 * b10 + a02 * b20)
        (a00 * b01 + a01 * b11 + a02 * b21)
        (a00 * b02 + a01 * b12 + a02 * b22)
        (a10 * b00 + a11 * b10 + a12 * b20)
        (a10 * b01 + a11 * b11 + a12 * b21)
        (a10 * b02 + a11 * b12 + a12 * b22)
        (a20 * b00 + a21 * b10 + a22 * b20)
        (a20 * b01 + a21 * b11 + a22 * b21)
        (a20 * b02 + a21 * b12 + a22 * b22) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-vacuity check: the empty-index normal-form matrix `normalFormMatrix 0 []` is not `1`. -/
theorem normalFormMatrix_zero_nil_ne_one : normalFormMatrix 0 [] ≠ 1 := by
  intro h
  have hmap := congrArg (fun M ↦ (M.map evOne) 0 0) h
  have hL : (normalFormMatrix 0 []).map evOne =
      mat3x3 (-1 : ℤ) 1 0 (-1) 0 1 (-1) 0 0 ^ 2 *
        mat3x3 (0 : ℤ) 0 (-1) 0 (-1) 0 (-1) 0 0 *
        mat3x3 (-1 : ℤ) 1 0 (-1) 0 1 (-1) 0 0 ^ 2 := by
    rw [normalFormMatrix_def, mul_zero, LaurentPolynomial.T_zero, one_smul]
    simp only [List.map_nil, List.prod_nil, Matrix.mul_one, Matrix.map_mul, Matrix.map_pow,
      evOne_matTBar, evOne_matD]
  have hcalc : (mat3x3 (-1 : ℤ) 1 0 (-1) 0 1 (-1) 0 0 ^ 2 *
      mat3x3 (0 : ℤ) 0 (-1) 0 (-1) 0 (-1) 0 0 *
      mat3x3 (-1 : ℤ) 1 0 (-1) 0 1 (-1) 0 0 ^ 2) 0 0 = 0 := by
    rw [sq, mat3x3_int_mul, mat3x3_int_mul, mat3x3_int_mul]
    simp
  rw [hL, hcalc] at hmap
  simp at hmap

private lemma theta_zpow_mul_pull (m₁ m₂ : ℤ) (a b : BraidGroup 4) :
    (theta ^ m₁ * a) * (theta ^ m₂ * b) = theta ^ (m₁ + m₂) * (a * b) := by
  have hc := theta_zpow_comm m₂ a
  calc
    (theta ^ m₁ * a) * (theta ^ m₂ * b)
        = theta ^ m₁ * (a * theta ^ m₂) * b := by group
    _ = theta ^ m₁ * (theta ^ m₂ * a) * b := by rw [hc]
    _ = (theta ^ m₁ * theta ^ m₂) * (a * b) := by group
    _ = theta ^ (m₁ + m₂) * (a * b) := by rw [← zpow_add]

/-- Non-vacuity check: `normalFormBraid (-4) [2, 2]` equals the nontrivial conjugate
`β⁻¹ * α * β` in `BraidGroup 4`. -/
theorem normalFormBraid_neg_four_two_two_eq :
    normalFormBraid (-4) [2, 2] = beta⁻¹ * alpha * beta := by
  have htau_inv : tau⁻¹ = theta ^ (-1 : ℤ) * tau ^ 3 := by
    rw [zpow_neg_one, ← tau_pow_four_eq_theta]
    group
  have hc_tau3 : tau ^ 3 * theta ^ (-1 : ℤ) = theta ^ (-1 : ℤ) * tau ^ 3 :=
    theta_zpow_comm (-1) (tau ^ 3)
  have hc_tau2 : tau ^ 2 * theta ^ (-1 : ℤ) = theta ^ (-1 : ℤ) * tau ^ 2 :=
    theta_zpow_comm (-1) (tau ^ 2)
  have hb_inv : beta⁻¹ = theta ^ (-1 : ℤ) * (tau ^ 2 * delta) := by
    rw [beta_inv_eq_tau_sq_delta_inv, ← theta_inv_mul_delta, ← mul_assoc, hc_tau2, mul_assoc]
  have ha_eq : alpha = theta ^ (-2 : ℤ) * (tau ^ 3 * delta * tau ^ 3) := by
    rw [alpha_eq_tau_inv_delta_inv_tau_cube, htau_inv, ← theta_inv_mul_delta]
    calc
      theta ^ (-1 : ℤ) * tau ^ 3 * (theta ^ (-1 : ℤ) * delta) * tau ^ 3
          = theta ^ (-1 : ℤ) * ((tau ^ 3 * theta ^ (-1 : ℤ)) * delta) * tau ^ 3 := by group
      _ = theta ^ (-1 : ℤ) * ((theta ^ (-1 : ℤ) * tau ^ 3) * delta) * tau ^ 3 := by
            rw [hc_tau3]
      _ = (theta ^ (-1 : ℤ) * theta ^ (-1 : ℤ)) * (tau ^ 3 * delta * tau ^ 3) := by group
      _ = theta ^ (-2 : ℤ) * (tau ^ 3 * delta * tau ^ 3) := by
            rw [← zpow_add]; rfl
  have hb_eq : beta = theta ^ (-1 : ℤ) * (delta * tau ^ 2) := by
    rw [beta_eq_delta_inv_mul_tau_sq, ← theta_inv_mul_delta, mul_assoc]
  have hexp : (-1 + (-2 + -1) : ℤ) = -4 := rfl
  have hval : ((2 : Fin 3).val + 1 : ℕ) = 3 := rfl
  rw [hb_inv, ha_eq, hb_eq, mul_assoc, theta_zpow_mul_pull, theta_zpow_mul_pull,
    normalFormBraid_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hval, hexp]
  group

/-- Non-vacuity check: the length-2 normal-form matrix `normalFormMatrix (-4) [2, 2]` is not
the identity matrix. -/
theorem normalFormMatrix_neg_four_two_two_ne_one : normalFormMatrix (-4) [2, 2] ≠ 1 := by
  intro h
  have hrev : ([2, 2] : List (Fin 3)).reverse = [2, 2] := rfl
  have hker : beta⁻¹ * alpha * beta ∈ burauKernel := by
    rw [mem_burauKernel_iff, ← normalFormBraid_neg_four_two_two_eq, rhoMatrix_normalFormBraid, hrev]
    exact h
  have halpha_ker : alpha ∈ burauKernel := by
    rw [burauKernel_def] at hker ⊢
    have hnorm : burauLeftRep.ker.Normal := MonoidHom.normal_ker burauLeftRep
    have h1 := hnorm.conj_mem (beta⁻¹ * alpha * beta) hker beta
    simpa [mul_assoc] using h1
  rw [mem_burauKernel_iff, rhoMatrix_alpha] at halpha_ker
  have h00 := congrFun (congrFun halpha_ker 0) 0
  rw [matA_def, mat3x3_00, Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

end Papers.arxiv_2109_01787
