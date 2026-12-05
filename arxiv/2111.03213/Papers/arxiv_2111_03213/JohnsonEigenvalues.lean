module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.JohnsonOperators

import Mathlib.Tactic.Positivity

/-!
# Commutation, Eigenvalues, Norms, and Orthogonality of Iterated Up Operators

This module formalizes the commutation, eigenvalue, norm, and orthogonality identities for the
Johnson incidence operators `veeOp`, `wedgeOp`, `johnsonAdjOp`, and `iterUpOp` for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Commutation identity**: `veeOp_eq_wedgeOp_sub` ($P^{\vee}_{\alpha, k} =
   P^{\wedge}_{\alpha, k} - (|\alpha| - 2k) I$), together with `veeOp_eq_johnsonAdjOp_add` and
   `wedgeOp_eq_johnsonAdjOp_add`.
2. **Eigenvalue action**: `veeOp_iterUpOp_of_downOp_eq_zero`, `wedgeOp_iterUpOp_of_downOp_eq_zero`,
   and `johnsonAdjOp_iterUpOp_of_downOp_eq_zero` for nullspace vectors
   $v \in \ker P^{\downarrow}_i$.
3. **Exact norm of iterated lifts**: `norm_iterUpOp_sq_of_downOp_eq_zero`,
   `norm_iterUpOp_sq_div_norm_sq`, `iterUpOp_eq_zero_of_card_sub_lt`, and `norm_iterUpOp_pos`.
4. **Orthogonality preservation**: `inner_iterUpOp_eq_zero`, `inner_iterUpOp_eq_zero_of_right`,
   and `inner_iterUpOp_eq_zero_of_ne`.

## Main declarations

- `Papers.arxiv_2111_03213.veeOp_eq_johnsonAdjOp_add`,
  `Papers.arxiv_2111_03213.wedgeOp_eq_johnsonAdjOp_add`,
  `Papers.arxiv_2111_03213.veeOp_eq_wedgeOp_sub`,
  `Papers.arxiv_2111_03213.veeOp_apply_eq_wedgeOp_sub`: commutation and Johnson-adjacency
  relations.
- `Papers.arxiv_2111_03213.veeOp_iterUpOp_of_downOp_eq_zero`,
  `Papers.arxiv_2111_03213.wedgeOp_iterUpOp_of_downOp_eq_zero`,
  `Papers.arxiv_2111_03213.johnsonAdjOp_iterUpOp_of_downOp_eq_zero`: eigenvalues of
  $P^{\uparrow}_{\alpha, i, k} v$ for $v \in \ker P^{\downarrow}_{\alpha, i}$.
- `Papers.arxiv_2111_03213.norm_iterUpOp_sq_of_downOp_eq_zero`,
  `Papers.arxiv_2111_03213.norm_iterUpOp_sq_div_norm_sq`,
  `Papers.arxiv_2111_03213.iterUpOp_eq_zero_of_card_sub_lt`,
  `Papers.arxiv_2111_03213.norm_iterUpOp_pos`: exact squared norm and vanishing threshold.
- `Papers.arxiv_2111_03213.inner_iterUpOp_eq_zero`,
  `Papers.arxiv_2111_03213.inner_iterUpOp_eq_zero_of_right`,
  `Papers.arxiv_2111_03213.inner_iterUpOp_eq_zero_of_ne`: orthogonality preservation and
  cross-level orthogonality.

## Source correspondence

From `slicenew.tex` (`arXiv:2111.03213v1`), Section 3.0:
- Commutation of `veeOp` and `wedgeOp` (`\label{lem:diffuddu}`, lines 252–254):
  `veeOp_eq_wedgeOp_sub`, `veeOp_eq_johnsonAdjOp_add`, `wedgeOp_eq_johnsonAdjOp_add`.
- Nullspace vectors lift to eigenvectors (`\label{claim:nulltoeig}`, lines 266–278):
  `veeOp_iterUpOp_of_downOp_eq_zero`, `wedgeOp_iterUpOp_of_downOp_eq_zero`,
  `johnsonAdjOp_iterUpOp_of_downOp_eq_zero`.
- Iterated lift norm (`\label{claim:normofup}`, lines 294–308):
  `norm_iterUpOp_sq_of_downOp_eq_zero`, `norm_iterUpOp_sq_div_norm_sq`,
  `iterUpOp_eq_zero_of_card_sub_lt`.
- Preservation of orthogonality (`\label{claim:ortho}`, lines 339–342): `inner_iterUpOp_eq_zero`,
  `inner_iterUpOp_eq_zero_of_right`, `inner_iterUpOp_eq_zero_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace

section Claims

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Relation between `veeOp k` and the Johnson adjacency operator `johnsonAdjOp k`:
`veeOp k = johnsonAdjOp k + (k : ℝ) • LinearMap.id`. -/
theorem veeOp_eq_johnsonAdjOp_add (k : ℕ) :
    veeOp (α := α) k = johnsonAdjOp k + (k : ℝ) • LinearMap.id := by
  cases k with
  | zero => simp
  | succ m =>
    refine LinearMap.ext fun f ↦ PiLp.ext fun x ↦ ?_
    simp only [veeOp_succ_apply, upOp_apply, downOp_succ_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, johnsonAdjOp_apply, Nat.cast_add, Nat.cast_one]
    have hswap : ∀ z : Slice α m,
        (if z.1 ⊆ x.1 then ∑ y : Slice α (m + 1), if z.1 ⊆ y.1 then f y else 0 else 0) =
          ∑ y : Slice α (m + 1), if z.1 ⊆ x.1 ∩ y.1 then f y else 0 := fun z ↦ by
      by_cases hzx : z.1 ⊆ x.1 <;> simp [hzx, subset_inter_iff]
    simp_rw [hswap]; rw [sum_comm]
    have hcoeff : ∀ y : Slice α (m + 1),
        (∑ z : Slice α m, if z.1 ⊆ x.1 ∩ y.1 then f y else 0) =
          (if (SimpleGraph.johnsonGraph α (m + 1)).Adj x y then f y else 0) +
            (if y = x then ((m : ℝ) + 1) * f y else 0) := fun y ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        show (univ.filter fun z : Slice α m ↦ z.1 ⊆ x.1 ∩ y.1) =
          univ.filter fun z : Slice α m ↦ ∅ ⊆ z.1 ∧ z.1 ⊆ x.1 ∩ y.1 by ext z; simp,
        card_slice_filter_subset (empty_subset (x.1 ∩ y.1)) m]
      simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      have hle : #(x.1 ∩ y.1) ≤ m + 1 := (card_le_card inter_subset_left).trans_eq x.2
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hxy : y = x := Subtype.ext <|
          (eq_of_subset_of_card_le inter_subset_right (by rw [heq, y.2])).symm.trans
            (eq_of_subset_of_card_le inter_subset_left (by rw [heq, x.2]))
        rw [heq, Nat.choose_succ_self_right, hxy]
        have hnadj : ¬ (SimpleGraph.johnsonGraph α (m + 1)).Adj x x := by
          rw [SimpleGraph.johnsonGraph_adj, inter_self, x.2]; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnadj), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        simp
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · have hadj : (SimpleGraph.johnsonGraph α (m + 1)).Adj x y := by
            rw [SimpleGraph.johnsonGraph_adj]; omega
          have hne : y ≠ x := fun hyx ↦ by rw [hyx, inter_self, x.2] at heq; omega
          rw [heq, Nat.choose_self, ite_eq_left_of_eq_true _ _ (eq_true hadj),
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
          simp
        · have hnadj : ¬ (SimpleGraph.johnsonGraph α (m + 1)).Adj x y := by
            rw [SimpleGraph.johnsonGraph_adj]; omega
          have hne : y ≠ x := fun hyx ↦ by rw [hyx, inter_self, x.2] at hlt'; omega
          rw [Nat.choose_eq_zero_of_lt hlt', ite_eq_right_of_eq_false _ _ (eq_false hnadj),
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
          simp
    simp_rw [hcoeff, sum_add_distrib]; congr 1
    rw [sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (fun hx ↦ absurd (mem_univ x) hx)]; simp

/-- Relation between `wedgeOp k` and the Johnson adjacency operator `johnsonAdjOp k`:
`wedgeOp k = johnsonAdjOp k + ((Fintype.card α : ℝ) - k) • LinearMap.id`. -/
theorem wedgeOp_eq_johnsonAdjOp_add (k : ℕ) :
    wedgeOp (α := α) k =
      johnsonAdjOp k + ((Fintype.card α : ℝ) - (k : ℝ)) • LinearMap.id := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun x ↦ ?_
  simp only [wedgeOp_apply, downOp_succ_apply, upOp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, johnsonAdjOp_apply]
  have hswap : ∀ z : Slice α (k + 1),
      (if x.1 ⊆ z.1 then ∑ y : Slice α k, if y.1 ⊆ z.1 then f y else 0 else 0) =
        ∑ y : Slice α k, if x.1 ∪ y.1 ⊆ z.1 ∧ z.1 ⊆ univ then f y else 0 := fun z ↦ by
    by_cases hxz : x.1 ⊆ z.1 <;> simp [hxz, union_subset_iff, subset_univ]
  simp_rw [hswap]; rw [sum_comm]
  have hk_le : k ≤ Fintype.card α := x.2 ▸ x.1.card_le_univ
  have hcoeff : ∀ y : Slice α k,
      (∑ z : Slice α (k + 1), if x.1 ∪ y.1 ⊆ z.1 ∧ z.1 ⊆ univ then f y else 0) =
        (if (SimpleGraph.johnsonGraph α k).Adj x y then f y else 0) +
          (if y = x then ((Fintype.card α : ℝ) - (k : ℝ)) * f y else 0) := fun y ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      card_slice_filter_subset (subset_univ (x.1 ∪ y.1)) (k + 1), card_univ]
    have hcard_ui := card_union_add_card_inter x.1 y.1; rw [x.2, y.2] at hcard_ui
    have hk_le_u : k ≤ #(x.1 ∪ y.1) := x.2.symm.trans_le (card_le_card subset_union_left)
    rcases eq_or_lt_of_le hk_le_u with heq | hlt
    · have hxy : y = x := Subtype.ext <|
        (eq_of_subset_of_card_le (subset_union_right (s₁ := x.1) (s₂ := y.1))
          (by rw [← heq, y.2])).trans
          (eq_of_subset_of_card_le (subset_union_left (s₁ := x.1) (s₂ := y.1))
            (by rw [← heq, x.2])).symm
      have hnadj : ¬ (SimpleGraph.johnsonGraph α k).Adj x y := by
        rw [SimpleGraph.johnsonGraph_adj, hxy, inter_self, x.2]; omega
      have hle1 : #(x.1 ∪ y.1) ≤ k + 1 := by omega
      have hsub1 : k + 1 - #(x.1 ∪ y.1) = 1 := by omega
      have hsub2 : Fintype.card α - #(x.1 ∪ y.1) = Fintype.card α - k := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle1), hsub1, hsub2, Nat.choose_one_right,
        Nat.cast_sub hk_le, ite_eq_right_of_eq_false _ _ (eq_false hnadj),
        ite_eq_left_of_eq_true _ _ (eq_true hxy), zero_add]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · have hadj : (SimpleGraph.johnsonGraph α k).Adj x y := by
          rw [SimpleGraph.johnsonGraph_adj]; omega
        have hne : y ≠ x := fun hyx ↦ by rw [hyx, union_self, x.2] at heq; omega
        have hle1 : #(x.1 ∪ y.1) ≤ k + 1 := by omega
        have hsub1 : k + 1 - #(x.1 ∪ y.1) = 0 := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hle1), hsub1, Nat.choose_zero_right, Nat.cast_one,
          one_mul, ite_eq_left_of_eq_true _ _ (eq_true hadj),
          ite_eq_right_of_eq_false _ _ (eq_false hne), add_zero]
      · have hnadj : ¬ (SimpleGraph.johnsonGraph α k).Adj x y := by
          rw [SimpleGraph.johnsonGraph_adj]; omega
        have hne : y ≠ x := fun hyx ↦ by rw [hyx, union_self, x.2] at hlt'; omega
        have hnle : ¬ #(x.1 ∪ y.1) ≤ k + 1 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnle), Nat.cast_zero, zero_mul,
          ite_eq_right_of_eq_false _ _ (eq_false hnadj),
          ite_eq_right_of_eq_false _ _ (eq_false hne), add_zero]
  simp_rw [hcoeff, sum_add_distrib]; congr 1
  rw [sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (fun hx ↦ absurd (mem_univ x) hx)]; simp

/-- Commutation identity between `veeOp` and `wedgeOp`:
$P^{\vee}_{\alpha, k} = P^{\wedge}_{\alpha, k} - (\#\alpha - 2k) I$. -/
theorem veeOp_eq_wedgeOp_sub (k : ℕ) :
    veeOp (α := α) k =
      wedgeOp (α := α) k - ((Fintype.card α : ℝ) - 2 * (k : ℝ)) • LinearMap.id := by
  rw [veeOp_eq_johnsonAdjOp_add, wedgeOp_eq_johnsonAdjOp_add]
  refine LinearMap.ext fun f ↦ PiLp.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Applied form of `veeOp_eq_wedgeOp_sub`: `veeOp k v = wedgeOp k v - (#α - 2k) • v`. -/
theorem veeOp_apply_eq_wedgeOp_sub (k : ℕ) (v : Space α k) :
    veeOp k v = wedgeOp k v - ((Fintype.card α : ℝ) - 2 * (k : ℝ)) • v := by
  rw [veeOp_eq_wedgeOp_sub k]; rfl

/-- If `downOp i v = 0`, then `iterUpOp i k v` is an eigenvector of `veeOp k` with eigenvalue
`(#α - k - i + 1) * (k - i)`. -/
theorem veeOp_iterUpOp_of_downOp_eq_zero {i : ℕ} (k : ℕ) {v : Space α i}
    (hv : downOp i v = 0) :
    veeOp k (iterUpOp i k v) =
      (((Fintype.card α : ℝ) - k - i + 1) * ((k : ℝ) - i)) • iterUpOp i k v := by
  induction k with
  | zero =>
    cases i with
    | zero => simp
    | succ i => rw [iterUpOp_eq_zero_of_lt (Nat.succ_pos i)]; simp
  | succ k ih =>
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · cases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
      | inl heq =>
        subst heq
        simp only [iterUpOp_self, LinearMap.id_apply, Nat.cast_succ, sub_self, mul_zero, zero_smul]
        cases k with
        | zero => simp [veeOp_succ_apply, show (downOp 1 : Space α 1 →ₗ[ℝ] Space α 0) v = 0 from hv]
        | succ m => simp [veeOp_succ_apply, hv]
      | inr hlt' => rw [iterUpOp_eq_zero_of_lt hlt']; simp
    · cases k with
      | zero =>
        simp only [iterUpOp_succ_of_le le_rfl, LinearMap.comp_apply, iterUpOp_self,
          LinearMap.id_apply, veeOp_succ_apply, Nat.cast_zero]
        rw [← wedgeOp_apply]
        have hw : wedgeOp 0 v = (Fintype.card α : ℝ) • v := by
          have h := veeOp_apply_eq_wedgeOp_sub 0 v
          simp only [veeOp_zero, LinearMap.zero_apply, Nat.cast_zero, mul_zero, sub_zero] at h
          exact eq_of_sub_eq_zero h.symm
        rw [hw, map_smul]; congr 1; ring
      | succ m =>
        have hstep : wedgeOp (m + 1) v = ((Fintype.card α : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) • v := by
          have h := veeOp_apply_eq_wedgeOp_sub (m + 1) v
          simp only [veeOp_succ_apply, hv, map_zero] at h
          exact eq_of_sub_eq_zero h.symm
        rw [iterUpOp_succ_of_le le_rfl, LinearMap.comp_apply, iterUpOp_self, LinearMap.id_apply,
          veeOp_succ_apply, ← wedgeOp_apply, hstep, map_smul]
        congr 1; push_cast; ring
    · have hik : i ≤ k := by omega
      have hwedge_k : wedgeOp k (iterUpOp i k v) =
          (((Fintype.card α : ℝ) - k - i) * ((k : ℝ) - i + 1)) • iterUpOp i k v := by
        have h := veeOp_apply_eq_wedgeOp_sub k (iterUpOp i k v)
        rw [ih, eq_sub_iff_add_eq] at h
        rw [← h, ← add_smul]; congr 1; ring
      rw [iterUpOp_succ_of_le hik, LinearMap.comp_apply, veeOp_succ_apply, ← wedgeOp_apply,
        hwedge_k, map_smul]
      congr 1; push_cast; ring

/-- If `downOp i v = 0`, then `iterUpOp i k v` is an eigenvector of `wedgeOp k` with eigenvalue
`(#α - k - i) * (k - i + 1)`. -/
theorem wedgeOp_iterUpOp_of_downOp_eq_zero {i : ℕ} (k : ℕ) {v : Space α i}
    (hv : downOp i v = 0) :
    wedgeOp k (iterUpOp i k v) =
      (((Fintype.card α : ℝ) - k - i) * ((k : ℝ) - i + 1)) • iterUpOp i k v := by
  have h := veeOp_apply_eq_wedgeOp_sub k (iterUpOp i k v)
  rw [veeOp_iterUpOp_of_downOp_eq_zero k hv, eq_sub_iff_add_eq] at h
  rw [← h, ← add_smul]; congr 1; ring

/-- Eigenvalue action of `johnsonAdjOp k` on `iterUpOp i k v` when `downOp i v = 0`. -/
theorem johnsonAdjOp_iterUpOp_of_downOp_eq_zero {i : ℕ} (k : ℕ) {v : Space α i}
    (hv : downOp i v = 0) :
    johnsonAdjOp k (iterUpOp i k v) =
      (((Fintype.card α : ℝ) - k - i + 1) * ((k : ℝ) - i) - k) • iterUpOp i k v := by
  have h := congrArg (· (iterUpOp i k v)) (veeOp_eq_johnsonAdjOp_add (α := α) k)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [veeOp_iterUpOp_of_downOp_eq_zero k hv] at h
  rw [sub_smul]; exact eq_sub_of_add_eq h.symm

/-- Multiplicative norm formula for iterated lifts of nullspace vectors: for `i ≤ k` and
`2 * i ≤ #α`, if `downOp i v = 0`, then `‖iterUpOp i k v‖ ^ 2` equals
`(#α - 2i)! * (k - i)! / (#α - k - i)! * ‖v‖ ^ 2` when `k ≤ #α - i`, and `0` otherwise. -/
theorem norm_iterUpOp_sq_of_downOp_eq_zero {i k : ℕ} (hik : i ≤ k) (hi : 2 * i ≤ Fintype.card α)
    {v : Space α i} (hv : downOp i v = 0) :
    ‖iterUpOp i k v‖ ^ 2 =
      (if k ≤ Fintype.card α - i then
        (((Fintype.card α - 2 * i).factorial * (k - i).factorial : ℝ) /
          ((Fintype.card α - k - i).factorial : ℝ))
      else 0) * ‖v‖ ^ 2 := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    have hpos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) := by positivity
    simp [div_self hpos.ne']
  | succ k ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · have hkni : k + 1 ≤ Fintype.card α - (k + 1) := by omega
      have hpos : (0 : ℝ) < ((Fintype.card α - 2 * (k + 1)).factorial : ℝ) := by positivity
      simp [hkni, show Fintype.card α - (k + 1) - (k + 1) = Fintype.card α - 2 * (k + 1) by omega,
        div_self hpos.ne']
    · have hik' : i ≤ k := by omega
      have hstep : ‖iterUpOp i (k + 1) v‖ ^ 2 =
          (((Fintype.card α : ℝ) - k - i) * ((k : ℝ) - i + 1)) * ‖iterUpOp i k v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, iterUpOp_succ_of_le hik', LinearMap.comp_apply,
          inner_upOp_eq_inner_wedgeOp, wedgeOp_iterUpOp_of_downOp_eq_zero k hv, inner_smul_right,
          real_inner_self_eq_norm_sq]
      rw [hstep, ih hik']
      by_cases hkn : k + 1 ≤ Fintype.card α - i
      · have hkn' : k ≤ Fintype.card α - i := by omega
        simp only [hkn, hkn', ↓reduceIte]
        have hsub_n : (Fintype.card α : ℝ) - k - i = ((Fintype.card α - k - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : i ≤ Fintype.card α - k), Nat.cast_sub (by omega)]
        have hsub_k : (k : ℝ) - i + 1 = ((k + 1 - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : i ≤ k + 1), Nat.cast_add, Nat.cast_one]; ring
        have hfac_n : (Fintype.card α - k - i).factorial =
            (Fintype.card α - k - i) * (Fintype.card α - (k + 1) - i).factorial := by
          rw [show Fintype.card α - k - i = (Fintype.card α - (k + 1) - i) + 1 by omega,
            Nat.factorial_succ]
        have hfac_k : (k + 1 - i).factorial = (k + 1 - i) * (k - i).factorial := by
          rw [show k + 1 - i = (k - i) + 1 by omega, Nat.factorial_succ]
        have hpos_den : (0 : ℝ) < ((Fintype.card α - (k + 1) - i).factorial : ℝ) := by positivity
        have hpos_step : (0 : ℝ) < ((Fintype.card α - k - i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < Fintype.card α - k - i)
        rw [hsub_n, hsub_k]; push_cast [hfac_n, hfac_k]
        field_simp [hpos_den.ne', hpos_step.ne']
      · simp only [hkn, ↓reduceIte, zero_mul]
        by_cases hkn' : k ≤ Fintype.card α - i
        · have hzero : (Fintype.card α : ℝ) - k - i = 0 := by
            have hcast : (i : ℝ) + k = Fintype.card α := by
              exact_mod_cast (by omega : i + k = Fintype.card α)
            linarith
          rw [hzero, zero_mul, zero_mul]
        · simp [hkn']

/-- Ratio norm formula for iterated lifts of nonzero nullspace vectors: for `i ≤ k`,
`2 * i ≤ #α`, `downOp i v = 0`, and `v ≠ 0`, `‖iterUpOp i k v‖ ^ 2 / ‖v‖ ^ 2` equals
`(#α - 2i)! * (k - i)! / (#α - k - i)!` when `k ≤ #α - i`, and `0` otherwise. -/
theorem norm_iterUpOp_sq_div_norm_sq {i k : ℕ} (hik : i ≤ k) (hi : 2 * i ≤ Fintype.card α)
    {v : Space α i} (hv : downOp i v = 0) (hv0 : v ≠ 0) :
    ‖iterUpOp i k v‖ ^ 2 / ‖v‖ ^ 2 =
      if k ≤ Fintype.card α - i then
        (((Fintype.card α - 2 * i).factorial * (k - i).factorial : ℝ) /
          ((Fintype.card α - k - i).factorial : ℝ))
      else 0 := by
  rw [norm_iterUpOp_sq_of_downOp_eq_zero hik hi hv,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0))]

/-- Vanishing above `#α - i`: if `2 * i ≤ #α`, `#α - i < k`, and `downOp i v = 0`, then
`iterUpOp i k v = 0`. -/
theorem iterUpOp_eq_zero_of_card_sub_lt {i k : ℕ} (hi : 2 * i ≤ Fintype.card α)
    (hk : Fintype.card α - i < k) {v : Space α i} (hv : downOp i v = 0) :
    iterUpOp i k v = 0 := by
  have hsq := norm_iterUpOp_sq_of_downOp_eq_zero (by omega : i ≤ k) hi hv
  have hnot : ¬ k ≤ Fintype.card α - i := by omega
  simp only [hnot, ↓reduceIte, zero_mul, sq_eq_zero_iff, norm_eq_zero] at hsq
  exact hsq

/-- Positivity of `‖iterUpOp i k v‖` in the non-vanishing regime `i ≤ k ≤ #α - i` when
`2 * i ≤ #α`, `downOp i v = 0`, and `v ≠ 0`. -/
theorem norm_iterUpOp_pos {i k : ℕ} (hik : i ≤ k) (hk : k ≤ Fintype.card α - i)
    (hi : 2 * i ≤ Fintype.card α) {v : Space α i} (hv : downOp i v = 0) (hv0 : v ≠ 0) :
    0 < ‖iterUpOp i k v‖ := by
  have hsq := norm_iterUpOp_sq_of_downOp_eq_zero hik hi hv
  simp only [hk, ↓reduceIte] at hsq
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hrhs : 0 <
      (((Fintype.card α - 2 * i).factorial * (k - i).factorial : ℝ) /
        ((Fintype.card α - k - i).factorial : ℝ)) * ‖v‖ ^ 2 := by positivity
  rw [← hsq] at hrhs
  exact lt_of_not_ge fun hle ↦ by
    have : ‖iterUpOp i k v‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [this] at hrhs; norm_num at hrhs

/-- Preservation of orthogonality under `iterUpOp`: if `⟪v₁, v₂⟫ = 0` and `downOp i v₁ = 0`,
then `⟪iterUpOp i k v₁, iterUpOp i k v₂⟫ = 0` for all `k : ℕ`. -/
theorem inner_iterUpOp_eq_zero {i : ℕ} (k : ℕ) {v₁ v₂ : Space α i}
    (horth : ⟪v₁, v₂⟫ = 0) (hv₁ : downOp i v₁ = 0) :
    ⟪iterUpOp i k v₁, iterUpOp i k v₂⟫ = 0 := by
  induction k with
  | zero =>
    cases i with
    | zero => simpa using horth
    | succ i => rw [iterUpOp_eq_zero_of_lt (Nat.succ_pos i)]; simp
  | succ k ih =>
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · cases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
      | inl heq => subst heq; simpa using horth
      | inr hlt' => rw [iterUpOp_eq_zero_of_lt hlt']; simp
    · rw [iterUpOp_succ_of_le le_rfl, LinearMap.comp_apply, LinearMap.comp_apply, iterUpOp_self,
        LinearMap.id_apply, LinearMap.id_apply, inner_upOp_eq_inner_wedgeOp, real_inner_comm]
      have hw := wedgeOp_iterUpOp_of_downOp_eq_zero k hv₁
      rw [iterUpOp_self, LinearMap.id_apply] at hw
      rw [inner_wedgeOp_eq_inner, hw, inner_smul_right, real_inner_comm, horth, mul_zero]
    · rw [iterUpOp_succ_of_le (by omega : i ≤ k), LinearMap.comp_apply, LinearMap.comp_apply,
        inner_upOp_eq_inner_wedgeOp, real_inner_comm, inner_wedgeOp_eq_inner,
        wedgeOp_iterUpOp_of_downOp_eq_zero k hv₁, inner_smul_right, real_inner_comm, ih, mul_zero]

/-- Right-side orthogonality preservation under `iterUpOp`: if `⟪v₁, v₂⟫ = 0` and
`downOp i v₂ = 0`, then `⟪iterUpOp i k v₁, iterUpOp i k v₂⟫ = 0`. -/
theorem inner_iterUpOp_eq_zero_of_right {i : ℕ} (k : ℕ) {v₁ v₂ : Space α i}
    (horth : ⟪v₁, v₂⟫ = 0) (hv₂ : downOp i v₂ = 0) :
    ⟪iterUpOp i k v₁, iterUpOp i k v₂⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_iterUpOp_eq_zero k (by rw [real_inner_comm]; exact horth) hv₂

/-- Orthogonality of lifted nullspace vectors from distinct levels `i₁ ≠ i₂` when
`i₁ + i₂ ≤ #α` (in particular whenever `i₁, i₂ ≤ min k (#α - k)`). -/
theorem inner_iterUpOp_eq_zero_of_ne {i₁ i₂ : ℕ} (k : ℕ) (hne : i₁ ≠ i₂)
    (hsum : i₁ + i₂ ≤ Fintype.card α) {v₁ : Space α i₁} {v₂ : Space α i₂}
    (hv₁ : downOp i₁ v₁ = 0) (hv₂ : downOp i₂ v₂ = 0) :
    ⟪iterUpOp i₁ k v₁, iterUpOp i₂ k v₂⟫ = 0 := by
  have heig :
      (((Fintype.card α : ℝ) - k - i₁ + 1) * ((k : ℝ) - i₁) -
        ((Fintype.card α : ℝ) - k - i₂ + 1) * ((k : ℝ) - i₂)) *
        ⟪iterUpOp i₁ k v₁, iterUpOp i₂ k v₂⟫ = 0 := by
    calc
      (((Fintype.card α : ℝ) - k - i₁ + 1) * ((k : ℝ) - i₁) -
          ((Fintype.card α : ℝ) - k - i₂ + 1) * ((k : ℝ) - i₂)) *
          ⟪iterUpOp i₁ k v₁, iterUpOp i₂ k v₂⟫
        = ⟪(((Fintype.card α : ℝ) - k - i₁ + 1) * ((k : ℝ) - i₁)) • iterUpOp i₁ k v₁,
            iterUpOp i₂ k v₂⟫ -
          ⟪iterUpOp i₁ k v₁,
            (((Fintype.card α : ℝ) - k - i₂ + 1) * ((k : ℝ) - i₂)) • iterUpOp i₂ k v₂⟫ := by
          rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
      _ = ⟪veeOp k (iterUpOp i₁ k v₁), iterUpOp i₂ k v₂⟫ -
          ⟪iterUpOp i₁ k v₁, veeOp k (iterUpOp i₂ k v₂)⟫ := by
          rw [veeOp_iterUpOp_of_downOp_eq_zero k hv₁, veeOp_iterUpOp_of_downOp_eq_zero k hv₂]
      _ = 0 := by rw [inner_veeOp_eq_inner, sub_self]
  have hdiff_eq :
      ((Fintype.card α : ℝ) - k - i₁ + 1) * ((k : ℝ) - i₁) -
        ((Fintype.card α : ℝ) - k - i₂ + 1) * ((k : ℝ) - i₂) =
      ((i₂ : ℝ) - i₁) * ((Fintype.card α : ℝ) + 1 - i₁ - i₂) := by ring
  have hdiff_ne :
      ((Fintype.card α : ℝ) - k - i₁ + 1) * ((k : ℝ) - i₁) -
        ((Fintype.card α : ℝ) - k - i₂ + 1) * ((k : ℝ) - i₂) ≠ 0 := by
    rw [hdiff_eq]
    have h1 : (i₂ : ℝ) - i₁ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
    have h2 : (Fintype.card α : ℝ) + 1 - i₁ - i₂ ≠ 0 := by
      have : (i₁ : ℝ) + i₂ ≤ Fintype.card α := by exact_mod_cast hsum
      linarith
    exact mul_ne_zero h1 h2
  exact (mul_eq_zero.mp heig).resolve_left hdiff_ne

end Claims

end Papers.arxiv_2111_03213
