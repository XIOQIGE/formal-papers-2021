module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2101_00748.Defs
public import Papers.arxiv_2101_00748.TreeLemma
public import Papers.arxiv_2101_00748.TreePruning

import Papers.arxiv_2101_00748.DotProductPaths
import Papers.arxiv_2101_00748.SphereFourier

/-!
# Sharp Tree-Homomorphism Bounds and Tree-Embedding Asymptotics over $F^d$

Sharp $\lambda = 3$ and $\lambda = 2$ tree-homomorphism bounds (`prunedDistSet`, `prunedProdSet`)
and the unconditional tree-embedding asymptotic theorem (,
`main.tex:232-242`) from `arXiv:2101.00748v1`. All public declarations live in
`namespace Papers.arxiv_2101_00748` without `[DecidableEq F]` or `[DecidableEq V]` binders.

## Main declarations

- **$\lambda = 3$ tree-homomorphism bounds**:
  `abs_distTreeMapCount_pruned3_sub_le_one`, `abs_prodTreeMapCount_pruned3_sub_le_one`,
  `abs_distTreeMapCount_pruned3_sub_le`, `abs_prodTreeMapCount_pruned3_sub_le`,
  `distTreeMapCount_pruned3_le_two_mul`, `prodTreeMapCount_pruned3_le_two_mul`.
- **Tree-embedding asymptotic**:
  `dist_tree_counting`, `prod_tree_counting`.

## Source correspondence (`main.tex`, `arXiv:2101.00748v1`)

- Section 1 (, `main.tex:231-242`):
  `dist_tree_counting`, `prod_tree_counting`.
- Section 4 (`main.tex:894-900`): `distTreeMapCount_pruned3_le_two_mul`,
  `prodTreeMapCount_pruned3_le_two_mul`.

## Formalization Notes

None (see `TreeLemma.lean` and `Errata.lean` for ).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Sharp $\lambda = 3$ tree-homomorphism bounds -/

section PrunedThree

private lemma rpow_add_one_div_two_eq_mul {q : ℝ} (hq : 0 < q) (d : ℕ) :
    q ^ (((d : ℝ) + 1) / 2) = q ^ (((d : ℝ) - 1) / 2) * q := by
  rw [show ((d : ℝ) + 1) / 2 = ((d : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add hq, Real.rpow_one]

private lemma sq_rpow_add_one_div_two {q : ℝ} (hq : 0 ≤ q) (d : ℕ) :
    (q ^ (((d : ℝ) + 1) / 2)) ^ 2 = q ^ (d + 1) := by
  rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq,
    show (((d : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private lemma rpow_div_card_le_rpow_neg {q : ℝ} (hq_pos : 0 < q) {d : ℕ} {ε M : ℝ}
    (hE : q ^ (((d : ℝ) + 1) / 2 + ε) ≤ M) :
    q ^ (((d : ℝ) + 1) / 2) / M ≤ q ^ (-ε) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  rw [div_le_iff₀ hM_pos]
  calc q ^ (((d : ℝ) + 1) / 2) = q ^ (-ε) * q ^ (((d : ℝ) + 1) / 2 + ε) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
    _ ≤ q ^ (-ε) * M := mul_le_mul_of_nonneg_left hE (by positivity)

private lemma pow_div_card_sq_le_rpow_neg {q : ℝ} (hq_pos : 0 < q) {d : ℕ} {ε M : ℝ}
    (hE : q ^ (((d : ℝ) + 1) / 2 + ε) ≤ M) :
    q ^ (d + 1) / M ^ 2 ≤ q ^ (-2 * ε) := by
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE
  rw [div_le_iff₀ (sq_pos_of_pos hM_pos), ← sq_rpow_add_one_div_two hq_pos.le d]
  have hpow2 : (q ^ (((d : ℝ) + 1) / 2 + ε)) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hE 2
  rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq_pos.le, mul_comm _ ((2 : ℕ) : ℝ),
    Nat.cast_ofNat] at hpow2
  have hsq : q ^ (2 * ((d : ℝ) + 1) / 2) =
      q ^ (-2 * ε) * q ^ (2 * (((d : ℝ) + 1) / 2 + ε)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq_pos.le,
    show (((d : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = 2 * ((d : ℝ) + 1) / 2 by push_cast; ring, hsq]
  exact mul_le_mul_of_nonneg_left hpow2 (by positivity)

private lemma abs_sq_div_sub_le_of_diff {α : Type*} {d : ℕ} {q a : ℝ} (hq : 0 < q)
    {E E' : Finset α} (hE'E : E' ⊆ E)
    (hQ : q ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤ a * (q ^ (d + 1) / (E.card : ℝ))) :
    |(E'.card : ℝ) ^ 2 / q - (E.card : ℝ) ^ 2 / q| ≤
      2 * a * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) ^ 2 := by
  set M : ℝ := (E.card : ℝ); set M' : ℝ := (E'.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hQ
  have hE'M : M' ≤ M := Nat.cast_le.mpr (Finset.card_le_card hE'E)
  rw [show M' ^ 2 / q - M ^ 2 / q = -((M + M') * (M - M') / q) by ring, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hE'M)) hq.le)]
  calc (M + M') * (M - M') / q
      ≤ (2 * M) * (a * (q ^ (d + 1) / M)) / q := by gcongr; linarith
    _ = 2 * a * (Q / q) * (Q / M) * M := by
        rw [← sq_rpow_add_one_div_two hq.le d]; dsimp only [Q]; field_simp [hM_pos.ne']
    _ = 2 * a * (M ^ 2 / q) * (Q / M) ^ 2 := by field_simp [hM_pos.ne']

private lemma abs_sq_div_sub_le_pruned3 {α : Type*} {d : ℕ} {q : ℝ} (hq : 0 < q)
    {E E' : Finset α} (hE'E : E' ⊆ E) (hQ : q ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤ q ^ (d + 1) / (E.card : ℝ)) :
    |(E'.card : ℝ) ^ 2 / q - (E.card : ℝ) ^ 2 / q| ≤
      2 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  set M : ℝ := (E.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hQ
  have h1 := abs_sq_div_sub_le_of_diff (a := 1) hq hE'E hQ
    (by dsimp only [M] at hdiff; simpa only [one_mul] using hdiff)
  have hQM : Q / M ≤ 1 := (div_le_one hM_pos).mpr hQ
  calc |(E'.card : ℝ) ^ 2 / q - M ^ 2 / q|
      ≤ 2 * 1 * (M ^ 2 / q) * (Q / M) ^ 2 := h1
    _ = 2 * (M ^ 2 / q) * (Q / M) * (Q / M) := by ring
    _ ≤ 2 * (M ^ 2 / q) * (Q / M) * 1 := by gcongr
    _ = 2 * (M ^ 2 / q) * (Q / M) := mul_one _

private lemma abs_treeMapSet_pruned3_sub_le_one {α : Type*} [Fintype α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    {d : ℕ} {q c : ℝ} (hq : 0 < q) (hc2 : c ≤ 2)
    {E E' : Finset α} (hE'E : E' ⊆ E) (hQ : q ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤ q ^ (d + 1) / (E.card : ℝ))
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) - q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (hV : Nat.card V = 2) :
    |((treeMapSet T E' R).ncard : ℝ) - (E.card : ℝ) ^ 2 / q| ≤
      4 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) :=
  (abs_treeMapSet_two_sub_le hR K hK1 hK0 hq hc2 hE'E (lt_of_lt_of_le (by positivity) hQ)
    (abs_sq_div_sub_le_pruned3 hq hE'E hQ hdiff) hbilin hT hV).trans_eq (by ring)

/-- Sharp $\lambda = 3$ tree-homomorphism bound for a single-edge tree (`r = 1`) in the distance
graph using second-moment pruning (`card_sub_prunedDistSet3_le`). -/
theorem abs_distTreeMapCount_pruned3_sub_le_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hV : Nat.card V = 2) (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F))
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(distTreeMapCount T (prunedDistSet E t 3) t : ℝ) -
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      4 * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) *
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  classical
  have h := abs_treeMapSet_pruned3_sub_le_one (fun _ _ h ↦ by rwa [sqDist_comm]) (distKernel t)
    (fun _ _ h ↦ distKernel_of_eq h) (fun _ _ h ↦ distKernel_of_ne h)
    (Nat.cast_pos.mpr Fintype.card_pos) le_rfl (prunedDistSet_subset E t 3) hE
    (card_sub_prunedDistSet3_le hchar hd ht E (lt_of_lt_of_le (by positivity) hE))
    (fun f g hf hg ↦ abs_sum_distKernel_sub_le hchar hd ht hf hg) hT hV
  rw [treeMapSet_def] at h
  rwa [distTreeMapCount_def]

/-- Sharp $\lambda = 3$ tree-homomorphism bound for a single-edge tree (`r = 1`) in the
dot-product graph using second-moment pruning (`card_sub_prunedProdSet3_le`). -/
theorem abs_prodTreeMapCount_pruned3_sub_le_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hV : Nat.card V = 2) (hT : T.IsTree) {d : ℕ}
    {F : Type*} [Field F] [Fintype F] {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F))
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(prodTreeMapCount T (prunedProdSet E t 3) t : ℝ) -
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      4 * ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) *
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  classical
  have h := abs_treeMapSet_pruned3_sub_le_one (fun _ _ h ↦ by rwa [dotProduct_comm]) (prodKernel t)
    (fun _ _ h ↦ prodKernel_of_eq h) (fun _ _ h ↦ prodKernel_of_ne h)
    (Nat.cast_pos.mpr Fintype.card_pos) one_le_two (prunedProdSet_subset E t 3) hE
    (card_sub_prunedProdSet3_le ht E (lt_of_lt_of_le (by positivity) hE))
    (fun f g hf hg ↦ (abs_sum_prodKernel_sub_le ht hf hg).trans_eq (by ring)) hT hV
  rw [treeMapSet_def] at h
  rwa [prodTreeMapCount_def]

private lemma abs_treeMapSet_pruned3_sub_le {α : Type*} [Fintype α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    {d : ℕ} {q c : ℝ} (hq : 0 < q) (hc2 : c ≤ 2)
    {E E' : Finset α} (hE'E : E' ⊆ E)
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤ q ^ (d + 1) / (E.card : ℝ))
    (hdeg : ∀ x ∈ E', ({y : α | y ∈ E' ∧ R x y}.ncard : ℝ) ≤ 3 * ((E.card : ℝ) / q))
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) - q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    {r : ℕ} (hr : 1 ≤ r) (hE : 4 * (3 : ℝ) ^ r * q ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ))
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (hV : Nat.card V = r + 1) :
    |((treeMapSet T E' R).ncard : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
      4 * (3 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / q ^ r) *
        (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  set M : ℝ := (E.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hQ : Q ≤ M := (le_mul_of_one_le_left (by positivity)
    (by have : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num); linarith)).trans hE
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hQ
  let err : ℕ → ℝ := fun k ↦ 4 * (3 : ℝ) ^ k * (M ^ (k + 1) / q ^ k) * (Q / M)
  let P : ℕ → Prop := fun k ↦ 4 * (3 : ℝ) ^ k * Q ≤ M
  refine abs_treeMapSet_ind_le hR K hK1 hK0 hq hc2 (by norm_num) hE'E hM_pos
    (abs_sq_div_sub_le_pruned3 hq hE'E hQ hdiff) hdeg hbilin
    err P (fun m hm ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (m + 1))) (by norm_num))
      (by positivity)).trans hm)
    (by
      simp only [err, M, Q, Nat.reduceAdd, pow_one]
      linarith [show 0 ≤ ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) by
        positivity])
    (fun m hm ↦ ?_) hr hE hT hV
  have hm' : 4 * (3 : ℝ) ^ (m + 1) * Q ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (m + 1))) (by norm_num))
      (by positivity)).trans hm
  have herr_bd : err (m + 1) ≤ M ^ (m + 2) / q ^ (m + 1) := by
    dsimp only [err]
    exact (by field_simp [hM_pos.ne'] :
        _ = ((4 * (3 : ℝ) ^ (m + 1) * Q) / M) * (M ^ (m + 2) / q ^ (m + 1))).trans_le
      ((mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hm') (by positivity)).trans_eq
        (one_mul _))
  refine ⟨herr_bd, ?_⟩
  have h1_le : 2 * (M ^ (m + 2) / q ^ (m + 2)) * (M - (E'.card : ℝ)) ≤
      2 * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := calc
    _ ≤ 2 * (M ^ (m + 2) / q ^ (m + 2)) * (Q ^ 2 / M) := by
          gcongr; simpa [Q, sq_rpow_add_one_div_two hq.le d] using hdiff
    _ = 2 * (M ^ (m + 3) / q ^ (m + 2)) * ((Q / M) * (Q / M)) := by
          rw [pow_succ M (m + 2)]; field_simp [hM_pos.ne']
    _ ≤ 2 * (M ^ (m + 3) / q ^ (m + 2)) * (1 * (Q / M)) := by
          gcongr; exact (div_le_one hM_pos).mpr hQ
    _ = _ := by ring
  have h2_eq : (M / q) * err (m + 1) =
      4 * (3 : ℝ) ^ (m + 1) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by
    dsimp only [err]; rw [pow_succ M (m + 2), pow_succ q (m + 1)]; ring
  have h3_le : (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) ≤ (3 : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast (3 : ℝ) (m + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h2_le : (2 : ℝ) ≤ 4 * (3 : ℝ) ^ (m + 1) := by
    have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num); linarith
  refine (add_le_add (add_le_add le_rfl h1_le) h2_eq.le).trans ?_
  calc _ ≤ 4 * (M ^ (m + 3) / q ^ (m + 2)) * ((3 : ℝ) ^ (m + 1) * (Q / M)) +
        4 * (3 : ℝ) ^ (m + 1) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) +
        4 * (3 : ℝ) ^ (m + 1) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by gcongr
    _ = err (m + 2) := by dsimp only [err]; rw [pow_succ (3 : ℝ) (m + 1)]; ring

/-- Sharp $\lambda = 3$ tree-homomorphism bound for arbitrary trees (`r ≥ 1`) in the distance
graph. -/
theorem abs_distTreeMapCount_pruned3_sub_le {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F))
    (hE : 4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(distTreeMapCount T (prunedDistSet E t 3) t : ℝ) -
        (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r| ≤
      4 * (3 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  classical
  have h := abs_treeMapSet_pruned3_sub_le (fun _ _ h ↦ by rwa [sqDist_comm]) (distKernel t)
    (fun _ _ h ↦ distKernel_of_eq h) (fun _ _ h ↦ distKernel_of_ne h)
    (Nat.cast_pos.mpr Fintype.card_pos) le_rfl (prunedDistSet_subset E t 3)
    (card_sub_prunedDistSet3_le hchar hd ht E (lt_of_lt_of_le (by positivity) hE))
    (ncard_prunedDistSet_neighbor_le E t 3)
    (fun f g hf hg ↦ abs_sum_distKernel_sub_le hchar hd ht hf hg) hr hE hT hV
  rw [treeMapSet_def] at h
  rwa [distTreeMapCount_def]

/-- Sharp $\lambda = 3$ tree-homomorphism bound for arbitrary trees (`r ≥ 1`) in the dot-product
graph. -/
theorem abs_prodTreeMapCount_pruned3_sub_le {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ}
    {F : Type*} [Field F] [Fintype F] {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F))
    (hE : 4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    |(prodTreeMapCount T (prunedProdSet E t 3) t : ℝ) -
        (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r| ≤
      4 * (3 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
        ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  classical
  have h := abs_treeMapSet_pruned3_sub_le (fun _ _ h ↦ by rwa [dotProduct_comm]) (prodKernel t)
    (fun _ _ h ↦ prodKernel_of_eq h) (fun _ _ h ↦ prodKernel_of_ne h)
    (Nat.cast_pos.mpr Fintype.card_pos) one_le_two (prunedProdSet_subset E t 3)
    (card_sub_prunedProdSet3_le ht E (lt_of_lt_of_le (by positivity) hE))
    (ncard_prunedProdSet_neighbor_le E t 3)
    (fun f g hf hg ↦ (abs_sum_prodKernel_sub_le ht hf hg).trans_eq (by ring)) hr hE hT hV
  rw [treeMapSet_def] at h
  rwa [prodTreeMapCount_def]

/-- Explicit `2 * |E|^(r+1) / |F|^r` upper bound on `distTreeMapCount T (prunedDistSet E t 3) t`
whenever `4 * 3^r * |F|^((d+1)/2) ≤ |E|`. -/
theorem distTreeMapCount_pruned3_le_two_mul {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F))
    (hE : 4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (distTreeMapCount T (prunedDistSet E t 3) t : ℝ) ≤
      2 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by
  have hbd := (abs_le.mp (abs_distTreeMapCount_pruned3_sub_le hr hV hT hd hchar ht E hE)).2
  have hM_pos : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE
  have hfac : 4 * (3 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
      ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) ≤
      (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r := by
    calc _ = ((4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) / (E.card : ℝ)) *
            ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by ring
      _ ≤ 1 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by
            gcongr; exact (div_le_one hM_pos).mpr hE
      _ = _ := one_mul _
  linarith

/-- Explicit `2 * |E|^(r+1) / |F|^r` upper bound on `prodTreeMapCount T (prunedProdSet E t 3) t`
whenever `4 * 3^r * |F|^((d+1)/2) ≤ |E|`. -/
theorem prodTreeMapCount_pruned3_le_two_mul {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ}
    {F : Type*} [Field F] [Fintype F] {t : F} (ht : t ≠ 0) (E : Finset (Fin d → F))
    (hE : 4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    (prodTreeMapCount T (prunedProdSet E t 3) t : ℝ) ≤
      2 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by
  have hbd := (abs_le.mp (abs_prodTreeMapCount_pruned3_sub_le hr hV hT ht E hE)).2
  have hM_pos : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE
  have hfac : 4 * (3 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
      ((Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) ≤
      (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r := by
    calc _ = ((4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2)) / (E.card : ℝ)) *
            ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by ring
      _ ≤ 1 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) := by
            gcongr; exact (div_le_one hM_pos).mpr hE
      _ = _ := one_mul _
  linarith

end PrunedThree

/-! ### 2. Unconditional tree-embedding theorem -/

section TreeCountingTheorem

private lemma one_le_d_of_card_gt {F : Type*} [Fintype F] [Nontrivial F] {d : ℕ}
    {E : Finset (Fin d → F)} {ε : ℝ} (_hε : 0 < ε)
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) < (E.card : ℝ)) :
    1 ≤ d := by
  by_contra hd0
  have hd_eq : d = 0 := by omega
  subst hd_eq
  have hcard1 : (E.card : ℝ) ≤ 1 := by
    have hle : E.card ≤ Fintype.card (Fin 0 → F) := Finset.card_le_univ E
    rw [Fintype.card_fun, Fintype.card_fin, pow_zero] at hle
    exact_mod_cast hle
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hpow : (1 : ℝ) < (Fintype.card F : ℝ) ^ (((0 : ℝ) + 1) / 2 + ε) :=
    Real.one_lt_rpow hq1 (by linarith)
  linarith

private lemma tree_counting_mid_core {V α : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ} {q lam : ℝ}
    (hq : 1 ≤ q) (hlam : 1 < lam) {ε : ℝ}
    {E E' : Finset α} (hE'E : E' ⊆ E) (R : α → α → Prop)
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤
      (4 / (lam - 1) ^ 2) * (q ^ (d + 1) / (E.card : ℝ) ^ 2) * (E.card : ℝ))
    (hdeg : ∀ x ∈ E', ({y : α | y ∈ E' ∧ R x y}.ncard : ℝ) ≤ lam * ((E.card : ℝ) / q))
    (hE : q ^ (((d : ℝ) + 1) / 2 + ε) ≤ (E.card : ℝ))
    (hfrac : 2 ≤ q ^ (2 * ε * (r : ℝ) / ((r : ℝ) + 1)) * (lam - 1) ^ 2)
    (hup : lam ^ r - 1 ≤ 8 * q ^ (-(2 * ε / ((r : ℝ) + 1))))
    (hlo : 1 ≤ 8 * q ^ (-(2 * ε / ((r : ℝ) + 1))))
    (n_T : ℕ) (hn_T : (n_T : ℝ) ≤ ((treeMapSet T E' R).ncard : ℝ)) :
    ((E.card : ℝ) - (E'.card : ℝ) ≤
        2 * q ^ (-(2 * ε / ((r : ℝ) + 1))) * (E.card : ℝ)) ∧
      |(n_T : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
        8 * ((E.card : ℝ) ^ (r + 1) / q ^ r) * q ^ (-(2 * ε / ((r : ℝ) + 1))) := by
  have hq_pos : 0 < q := by linarith
  set M : ℝ := (E.card : ℝ)
  set eta : ℝ := q ^ (-(2 * ε / ((r : ℝ) + 1)))
  have heta_pos : 0 < eta := Real.rpow_pos_of_pos hq_pos _
  have hqm2 : q ^ (d + 1) / M ^ 2 ≤ q ^ (-2 * ε) := pow_div_card_sq_le_rpow_neg hq_pos hE
  have hpow_eta : q ^ (-2 * ε) = q ^ (-(2 * ε * (r : ℝ) / ((r : ℝ) + 1))) * eta := by
    dsimp only [eta]; rw [← Real.rpow_add hq_pos]; congr 1
    field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity]; ring
  have hden : 4 / (lam - 1) ^ 2 * q ^ (-(2 * ε * (r : ℝ) / ((r : ℝ) + 1))) ≤ 2 := by
    have hinv : q ^ (-(2 * ε * (r : ℝ) / ((r : ℝ) + 1))) =
        (q ^ (2 * ε * (r : ℝ) / ((r : ℝ) + 1)))⁻¹ := Real.rpow_neg hq_pos.le _
    have hlam_sq : 0 < (lam - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlam)
    have hqp : 0 < q ^ (2 * ε * (r : ℝ) / ((r : ℝ) + 1)) := Real.rpow_pos_of_pos hq_pos _
    rw [hinv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ (mul_pos hlam_sq hqp)]
    linarith
  have hdiff_bd : M - (E'.card : ℝ) ≤ 2 * eta * M := by
    calc M - (E'.card : ℝ) ≤ (4 / (lam - 1) ^ 2) * q ^ (-2 * ε) * M := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqm2 (by positivity : 0 ≤ 4 / (lam - 1) ^ 2))
            (Nat.cast_nonneg E.card)
          exact hdiff.trans this
      _ = (4 / (lam - 1) ^ 2 * q ^ (-(2 * ε * (r : ℝ) / ((r : ℝ) + 1)))) * eta * M := by
          rw [hpow_eta]; ring
      _ ≤ 2 * eta * M := by gcongr
  have hB_nn : 0 ≤ lam * (M / q) := by positivity
  have htree := ncard_treeMapSet_le E' hB_nn hdeg hT hV
  have hnT_up : (n_T : ℝ) ≤ lam ^ r * (M ^ (r + 1) / q ^ r) := by
    have hE'M : (E'.card : ℝ) ≤ M := Nat.cast_le.mpr (Finset.card_le_card hE'E)
    calc (n_T : ℝ) ≤ ((treeMapSet T E' R).ncard : ℝ) := hn_T
      _ ≤ (E'.card : ℝ) * (lam * (M / q)) ^ r := htree
      _ ≤ M * (lam * (M / q)) ^ r := by gcongr
      _ = lam ^ r * (M ^ (r + 1) / q ^ r) := by rw [mul_pow, div_pow, pow_succ']; ring
  set main : ℝ := M ^ (r + 1) / q ^ r
  have hmain_nn : 0 ≤ main := by positivity
  refine ⟨hdiff_bd, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · calc (n_T : ℝ) - main ≤ lam ^ r * main - main := sub_le_sub_right hnT_up _
      _ = (lam ^ r - 1) * main := by ring
      _ ≤ (8 * eta) * main := mul_le_mul_of_nonneg_right hup hmain_nn
      _ = 8 * main * eta := by ring
  · calc main - (n_T : ℝ) ≤ main := sub_le_self main (Nat.cast_nonneg _)
      _ = 1 * main := (one_mul _).symm
      _ ≤ (8 * eta) * main := mul_le_mul_of_nonneg_right hlo hmain_nn
      _ = 8 * main * eta := by ring

private lemma two_mul_sq_le_pow_two : ∀ r : ℕ, 7 ≤ r → 2 * r ^ 2 ≤ 2 ^ r
  | 7, _ => by norm_num
  | r + 8, _ => by
    have ih := two_mul_sq_le_pow_two (r + 7) (by omega)
    have hstep : 2 * (r + 8) ^ 2 ≤ 2 * (2 * (r + 7) ^ 2) := by
      have : (r + 8) ^ 2 ≤ 2 * (r + 7) ^ 2 := by nlinarith
      linarith
    calc 2 * (r + 8) ^ 2 ≤ 2 * (2 * (r + 7) ^ 2) := hstep
      _ ≤ 2 * 2 ^ (r + 7) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 8) := by rw [← pow_succ']

private lemma eight_mul_three_pow_sq_le_ten_pow :
    ∀ r : ℕ, 5 ≤ r → 8 * 3 ^ r * r ^ 2 ≤ 10 ^ r
  | 5, _ => by norm_num
  | r + 6, _ => by
    have ih := eight_mul_three_pow_sq_le_ten_pow (r + 5) (by omega)
    have hsq : 3 * (r + 6) ^ 2 ≤ 10 * (r + 5) ^ 2 := by nlinarith
    calc 8 * 3 ^ (r + 6) * (r + 6) ^ 2 = 8 * 3 ^ (r + 5) * (3 * (r + 6) ^ 2) := by
          rw [pow_succ]; ring
      _ ≤ 8 * 3 ^ (r + 5) * (10 * (r + 5) ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 10 * (8 * 3 ^ (r + 5) * (r + 5) ^ 2) := by ring
      _ ≤ 10 * 10 ^ (r + 5) := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (r + 6) := by rw [← pow_succ']

private lemma mid_lam_bound_17_5 {r : ℕ} (hr : 3 ≤ r) :
    2 ≤ (2 : ℝ) ^ r * ((17 / 5 : ℝ) ^ ((r : ℝ)⁻¹) - 1) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set lam : ℝ := (17 / 5 : ℝ) ^ ((r : ℝ)⁻¹)
  have hpow_le : ∀ {c : ℝ}, 0 ≤ c → (1 + c) ^ r ≤ 17 / 5 → c ≤ lam - 1 := by
    intro c hc h1c
    have h1 : 1 + c ≤ lam := by
      rw [← Real.rpow_natCast (1 + c) r] at h1c
      calc 1 + c = ((1 + c) ^ (r : ℝ)) ^ ((r : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
        _ ≤ (17 / 5 : ℝ) ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1c (by positivity)
    linarith
  rcases (by omega : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ 7 ≤ r) with
    rfl | rfl | rfl | rfl | hr7
  · have hc := hpow_le (c := 1 / 2) (by norm_num) (by norm_num)
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    linarith
  · have hc : (5 / 14 : ℝ) ≤ lam - 1 := hpow_le (by norm_num) (by norm_num)
    have hsq : (5 / 14 : ℝ) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    nlinarith
  · have hc := hpow_le (c := 1 / 4) (by norm_num) (by norm_num)
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    nlinarith
  · have hc := hpow_le (c := 1 / 5) (by norm_num) (by norm_num)
    have hsq : (1 / 5 : ℝ) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    nlinarith
  · have hlog : 1 ≤ Real.log (17 / 5) := by
      have h4 : (81 / 256 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        rw [← Real.exp_neg, show -(1 : ℝ) = (4 : ℕ) * -(1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
        exact (by norm_num : (81 / 256 : ℝ) = (3 / 4) ^ 4) ▸ pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) 4
      have hexp : Real.exp 1 < 17 / 5 := by
        nlinarith [h4, Real.exp_pos (1 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 : ℝ)).ne']
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp.le
    have hlam_ge : 1 / (r : ℝ) ≤ lam - 1 := by
      have hre : lam = Real.exp (Real.log (17 / 5) * (r : ℝ)⁻¹) := by
        dsimp only [lam]; rw [Real.rpow_def_of_pos (by norm_num)]
      have hexp := Real.add_one_le_exp (Real.log (17 / 5) * (r : ℝ)⁻¹)
      have hdiv : 1 / (r : ℝ) ≤ Real.log (17 / 5) * (r : ℝ)⁻¹ := by
        rw [one_div]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hr_pos.le)
      linarith
    have hsq : (1 / (r : ℝ)) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hlam_ge 2
    have hnat : (2 : ℝ) * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := by exact_mod_cast two_mul_sq_le_pow_two r hr7
    calc (2 : ℝ) = (2 * (r : ℝ) ^ 2) * (1 / (r : ℝ)) ^ 2 := by field_simp [hr_pos.ne']
      _ ≤ (2 : ℝ) ^ r * (lam - 1) ^ 2 := mul_le_mul hnat hsq (by positivity) (by positivity)

private lemma mid_lam_bound_2 {r : ℕ} (hr : 3 ≤ r) :
    2 ≤ (10 / 3 : ℝ) ^ r * ((2 : ℝ) ^ ((r : ℝ)⁻¹) - 1) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set lam : ℝ := (2 : ℝ) ^ ((r : ℝ)⁻¹)
  have hpow_le : ∀ {c : ℝ}, 0 ≤ c → (1 + c) ^ r ≤ 2 → c ≤ lam - 1 := by
    intro c hc h1c
    have h1 : 1 + c ≤ lam := by
      rw [← Real.rpow_natCast (1 + c) r] at h1c
      calc 1 + c = ((1 + c) ^ (r : ℝ)) ^ ((r : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
        _ ≤ (2 : ℝ) ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1c (by positivity)
    linarith
  rcases (by omega : r = 3 ∨ r = 4 ∨ 5 ≤ r) with rfl | rfl | hr5
  · have hc := hpow_le (c := 1 / 4) (by norm_num) (by norm_num)
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    nlinarith
  · have hc := hpow_le (c := 1 / 7) (by norm_num) (by norm_num)
    have hsq : (1 / 7 : ℝ) ^ 2 ≤ (lam - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    nlinarith
  · have hlog : 1 / 2 ≤ Real.log 2 := by
      have hsq : (9 / 16 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg, show -(1 / 2 : ℝ) = (2 : ℕ) * -(1 / 4 : ℝ) by norm_num,
          Real.exp_nat_mul]
        exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2) ▸ pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) 2
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith [hsq, Real.exp_pos (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
      exact (Real.le_log_iff_exp_le zero_lt_two).mpr hexp.le
    have hlam_ge : 1 / (2 * (r : ℝ)) ≤ lam - 1 := by
      have hre : lam = Real.exp (Real.log 2 * (r : ℝ)⁻¹) := by
        dsimp only [lam]; rw [Real.rpow_def_of_pos zero_lt_two]
      have hexp := Real.add_one_le_exp (Real.log 2 * (r : ℝ)⁻¹)
      have hdiv : 1 / (2 * (r : ℝ)) ≤ Real.log 2 * (r : ℝ)⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hr_pos.le)
        linarith [show 1 / (2 * (r : ℝ)) = 1 / 2 * (r : ℝ)⁻¹ by ring]
      linarith
    have hsq : (1 / (2 * (r : ℝ))) ^ 2 ≤ (lam - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlam_ge 2
    have hnat : (8 : ℝ) * (r : ℝ) ^ 2 ≤ (10 / 3 : ℝ) ^ r := by
      have hn : (8 * 3 ^ r * r ^ 2 : ℝ) ≤ (10 : ℝ) ^ r := by
        exact_mod_cast eight_mul_three_pow_sq_le_ten_pow r hr5
      rw [div_pow, le_div_iff₀ (by positivity)]; linarith
    calc (2 : ℝ) = (8 * (r : ℝ) ^ 2) * (1 / (2 * (r : ℝ))) ^ 2 := by field_simp [hr_pos.ne']; ring
      _ ≤ (10 / 3 : ℝ) ^ r * (lam - 1) ^ 2 := mul_le_mul hnat hsq (by positivity) (by positivity)

private lemma abs_treeMapSet_pruned2_sub_le {α : Type*} [Fintype α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x) (K : α → α → ℝ)
    (hK1 : ∀ x y, R x y → K x y = 1) (hK0 : ∀ x y, ¬R x y → K x y = 0)
    {d : ℕ} {q c : ℝ} (hq : 1 ≤ q) (hc2 : c ≤ 2)
    {E E' : Finset α} (hE'E : E' ⊆ E)
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤
      4 * (q ^ (d + 1) / (E.card : ℝ) ^ 2) * (E.card : ℝ))
    (hdeg : ∀ x ∈ E', ({y : α | y ∈ E' ∧ R x y}.ncard : ℝ) ≤ 2 * ((E.card : ℝ) / q))
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) - q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hE : q ^ (((d : ℝ) + 1) / 2 + ε) < (E.card : ℝ))
    (hx8 : 8 < q ^ (2 * ε / ((r : ℝ) + 1)))
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (hV : Nat.card V = r + 1) :
    |((treeMapSet T E' R).ncard : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
      5 * (2 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / q ^ r) *
        (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
  have hq_pos : 0 < q := by linarith
  set M : ℝ := (E.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  have hQ_le : Q ≤ M := by
    have hqε : 1 ≤ q ^ ε := Real.one_le_rpow hq (by
      by_contra! hle
      have hx1 : q ^ (2 * ε / ((r : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by positivity))
      linarith)
    calc Q ≤ Q * q ^ ε := le_mul_of_one_le_right (by positivity) hqε
      _ = q ^ (((d : ℝ) + 1) / 2 + ε) := (Real.rpow_add hq_pos _ _).symm
      _ ≤ M := hE.le
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hQ_le
  have hQM_sq : ∀ k : ℕ, k ≤ r → (5 * (2 : ℝ) ^ k * (Q / M)) ^ 2 ≤ 1 := by
    intro k hk
    have hqm : Q / M ≤ q ^ (-ε) := rpow_div_card_le_rpow_neg hq_pos hE.le
    have hqε_sq : (q ^ (-ε)) ^ 2 ≤ (8 : ℝ)⁻¹ ^ (r + 1) := by
      rw [← Real.rpow_natCast (q ^ (-ε)) 2, ← Real.rpow_mul hq_pos.le,
        show (-ε) * ((2 : ℕ) : ℝ) = -(2 * ε / ((r : ℝ) + 1)) * ((r + 1 : ℕ) : ℝ) by
          push_cast; field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity],
        Real.rpow_mul hq_pos.le, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_lt_inv₀ (by linarith) (by norm_num)).mpr hx8).le (r + 1)
    have hpow2 : (Q / M) ^ 2 ≤ (8 : ℝ)⁻¹ ^ (r + 1) :=
      (pow_le_pow_left₀ (by positivity) hqm 2).trans hqε_sq
    calc (5 * (2 : ℝ) ^ k * (Q / M)) ^ 2 = 25 * (4 : ℝ) ^ k * (Q / M) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      _ ≤ 25 * (4 : ℝ) ^ r * (8 : ℝ)⁻¹ ^ (r + 1) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by norm_num))
            hpow2 (by positivity) (by positivity)
      _ = (25 / 32 : ℝ) * (1 / 2 : ℝ) ^ (r - 2) := by
          obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
          rw [show t + 2 - 2 = t by omega, pow_add, pow_add (8 : ℝ)⁻¹ (t + 2) 1, pow_add (8 : ℝ)⁻¹]
          have hpowt : (4 : ℝ) ^ t * (8 : ℝ)⁻¹ ^ t = (1 / 2 : ℝ) ^ t := by
            rw [← mul_pow]; norm_num
          calc 25 * ((4 : ℝ) ^ t * (4 : ℝ) ^ 2) * ((8 : ℝ)⁻¹ ^ t * (8 : ℝ)⁻¹ ^ 2 * 8⁻¹ ^ 1)
              = (25 * 4 ^ 2 * 8⁻¹ ^ 2 * 8⁻¹ ^ 1) * ((4 : ℝ) ^ t * (8 : ℝ)⁻¹ ^ t) := by ring
            _ = (25 / 32 : ℝ) * (1 / 2 : ℝ) ^ t := by rw [hpowt]; norm_num
      _ ≤ (25 / 32 : ℝ) * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ 1 := by norm_num
  have hQM_le : ∀ k : ℕ, k ≤ r → 5 * (2 : ℝ) ^ k * (Q / M) ≤ 1 := fun k hk ↦
    le_of_sq_le_sq ((hQM_sq k hk).trans_eq (one_pow 2).symm) zero_le_one
  have hQM_18 : Q / M ≤ 1 / 8 := by
    have h := hQM_le 2 (by omega)
    norm_num at h; linarith
  have hdiff_M : M - (E'.card : ℝ) ≤ 4 * (Q ^ 2 / M) := by
    refine hdiff.trans_eq ?_
    dsimp only [Q, M]; rw [← sq_rpow_add_one_div_two hq_pos.le d]; field_simp [hM_pos.ne']
  have hdiff2 : |(E'.card : ℝ) ^ 2 / q - M ^ 2 / q| ≤ 8 * (M ^ 2 / q) * (Q / M) ^ 2 := by
    refine (abs_sq_div_sub_le_of_diff (a := 4) hq_pos hE'E hQ_le
      (hdiff.trans_eq (by dsimp only [M]; field_simp [hM_pos.ne']))).trans_eq ?_
    dsimp only [Q, M]; ring
  let err : ℕ → ℝ := fun k ↦ 5 * (2 : ℝ) ^ k * (M ^ (k + 1) / q ^ k) * (Q / M)
  let P : ℕ → Prop := fun k ↦ k ≤ r
  refine abs_treeMapSet_ind_le hR K hK1 hK0 hq_pos hc2 zero_le_two hE'E hM_pos hdiff2 hdeg
    hbilin err P (fun m hm ↦ Nat.le_of_succ_le hm) ?_ (fun m hm ↦ ?_) (by omega) le_rfl hT hV
  · simp only [err, M, Q, pow_one, show (1 + 1 : ℕ) = 2 by rfl]
    have h1 : 8 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) ^ 2 ≤
        8 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by
      have hqm1 : Q / M ≤ 1 := by linarith
      dsimp only [Q, M] at hqm1 ⊢
      calc 8 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) ^ 2
          = 8 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) *
              (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := by ring
        _ ≤ 8 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) * 1 := by gcongr
        _ = 8 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)) := mul_one _
    linarith
  · have herr_bd : err (m + 1) ≤ M ^ (m + 2) / q ^ (m + 1) := by
      dsimp only [err]
      calc 5 * (2 : ℝ) ^ (m + 1) * (M ^ (m + 2) / q ^ (m + 1)) * (Q / M)
          = (5 * (2 : ℝ) ^ (m + 1) * (Q / M)) * (M ^ (m + 2) / q ^ (m + 1)) := by ring
        _ ≤ 1 * (M ^ (m + 2) / q ^ (m + 1)) := by
            gcongr; exact hQM_le (m + 1) (by omega)
        _ = M ^ (m + 2) / q ^ (m + 1) := one_mul _
    refine ⟨herr_bd, ?_⟩
    have h1_le : 2 * (M ^ (m + 2) / q ^ (m + 2)) * (M - (E'.card : ℝ)) ≤
        8 * (Q / M) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := calc
      _ ≤ 2 * (M ^ (m + 2) / q ^ (m + 2)) * (4 * (Q ^ 2 / M)) := by gcongr
      _ = 8 * (Q / M) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by
          dsimp only [Q, M]; rw [pow_succ _ (m + 2)]; field_simp [hM_pos.ne']; ring
    have h2_eq : (M / q) * err (m + 1) =
        5 * (2 : ℝ) ^ (m + 1) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by
      dsimp only [err]; rw [pow_succ M (m + 2), pow_succ q (m + 1)]; ring
    have hcoef : 4 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) + 8 * (Q / M) ≤ 5 * (2 : ℝ) ^ (m + 1) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · have hsqrt2 : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) ≤ 3 / 2 := by
          rw [Nat.cast_one, ← Real.sqrt_eq_rpow]
          exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        norm_num; linarith
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have h2pow : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
          rw [← Real.rpow_natCast (2 : ℝ) m]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            push_cast; linarith)
        have h1_2m : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        rw [pow_succ (2 : ℝ) m] at h1_2m ⊢
        linarith
    refine (add_le_add (add_le_add le_rfl h1_le) h2_eq.le).trans ?_
    dsimp only [err]
    calc 4 * (M ^ (m + 3) / q ^ (m + 2)) * ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * (Q / M)) +
          8 * (Q / M) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) +
          5 * (2 : ℝ) ^ (m + 1) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M)
        = (4 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) + 8 * (Q / M) + 5 * (2 : ℝ) ^ (m + 1)) *
            (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by ring
      _ ≤ (5 * (2 : ℝ) ^ (m + 1) + 5 * (2 : ℝ) ^ (m + 1)) *
            (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by gcongr
      _ = 5 * (2 : ℝ) ^ (m + 2) * (M ^ (m + 3) / q ^ (m + 2)) * (Q / M) := by
          rw [pow_succ (2 : ℝ) (m + 1)]; ring

private lemma sq_440_add_sq_le : ∀ r : ℕ, 2 ≤ r → ((440 + (r + 1) ^ 2 : ℕ) : ℝ) ^ 2 ≤
    8 * 88 ^ 2 * (2 : ℝ) ^ r
  | 2, _ => by norm_num
  | r + 3, _ => by
    have ih := sq_440_add_sq_le (r + 2) (by omega)
    have hlin : (5 : ℝ) * ((440 + (r + 3 + 1) ^ 2 : ℕ) : ℝ) ≤
        7 * ((440 + (r + 2 + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have hsq : ((440 + (r + 3 + 1) ^ 2 : ℕ) : ℝ) ^ 2 ≤
        2 * ((440 + (r + 2 + 1) ^ 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc ((440 + (r + 3 + 1) ^ 2 : ℕ) : ℝ) ^ 2
        ≤ 2 * ((440 + (r + 2 + 1) ^ 2 : ℕ) : ℝ) ^ 2 := hsq
      _ ≤ 2 * (8 * 88 ^ 2 * (2 : ℝ) ^ (r + 2)) := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = 8 * 88 ^ 2 * (2 : ℝ) ^ (r + 3) := by rw [pow_succ (2 : ℝ) (r + 2)]; ring

private lemma tree_counting_large_regime {α : Type*} {r : ℕ}
    (hr : 2 ≤ r) {d : ℕ} {q : ℝ}
    (hq : 2 ≤ q) {ε : ℝ} (_hε : 0 < ε)
    {E E' : Finset α} (hE_le_qd : (E.card : ℝ) ≤ q ^ d)
    (hE : q ^ (((d : ℝ) + 1) / 2 + ε) < (E.card : ℝ))
    (hx8 : 8 < q ^ (2 * ε / ((r : ℝ) + 1)))
    (hdiff : (E.card : ℝ) - (E'.card : ℝ) ≤ 4 * (q ^ (d + 1) / (E.card : ℝ) ^ 2) * (E.card : ℝ))
    {n_map n_emb : ℕ}
    (hmap : |(n_map : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
      5 * (2 : ℝ) ^ r * ((E.card : ℝ) ^ (r + 1) / q ^ r) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)))
    (hcoll : (n_map : ℝ) - (n_emb : ℝ) ≤
      ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) * ((E.card : ℝ) ^ r / q ^ (r - 1)))
    (hle : n_emb ≤ n_map) :
    ((E.card : ℝ) - (E'.card : ℝ) ≤ 2 * q ^ (-(2 * ε / ((r : ℝ) + 1))) * (E.card : ℝ)) ∧
      |(n_emb : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
        8 * ((E.card : ℝ) ^ (r + 1) / q ^ r) * q ^ (-(2 * ε / ((r : ℝ) + 1))) := by
  have hq_pos : 0 < q := by linarith
  set M : ℝ := (E.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  set x : ℝ := q ^ (2 * ε / ((r : ℝ) + 1)); set eta : ℝ := q ^ (-(2 * ε / ((r : ℝ) + 1)))
  have heta_eq : eta = x⁻¹ := Real.rpow_neg hq_pos.le (2 * ε / ((r : ℝ) + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE.le
  have hqm : Q / M ≤ q ^ (-ε) := rpow_div_card_le_rpow_neg hq_pos hE.le
  have hq2ε : q ^ (-2 * ε) ≤ (1 / 2 : ℝ) * eta := by
    have hpow : q ^ (-2 * ε) = x⁻¹ ^ r * eta := by
      dsimp only [eta, x]
      rw [← Real.rpow_neg hq_pos.le, ← Real.rpow_natCast (q ^ _),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
      congr 1; field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity]; ring
    have hxr : x⁻¹ ^ r ≤ (1 / 8 : ℝ) := by
      have hx_inv : x⁻¹ ≤ (1 / 8 : ℝ) := by
        rw [one_div]; exact ((inv_lt_inv₀ (by linarith) (by norm_num)).mpr hx8).le
      calc x⁻¹ ^ r ≤ (1 / 8 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hx_inv r
        _ ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
        _ ≤ 1 / 8 := by norm_num
    rw [hpow]
    calc x⁻¹ ^ r * eta ≤ (1 / 8 : ℝ) * eta := by gcongr
      _ ≤ (1 / 2 : ℝ) * eta := by gcongr; norm_num
  have hdiff_bd : M - (E'.card : ℝ) ≤ 2 * eta * M := by
    have hqm2 : q ^ (d + 1) / M ^ 2 ≤ q ^ (-2 * ε) := pow_div_card_sq_le_rpow_neg hq_pos hE.le
    calc M - (E'.card : ℝ) ≤ 4 * q ^ (-2 * ε) * M :=
          hdiff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqm2 (by norm_num))
            hM_pos.le)
      _ ≤ 4 * ((1 / 2 : ℝ) * eta) * M := by gcongr
      _ = 2 * eta * M := by ring
  have hqd_lo : 22 ≤ q ^ (((d : ℝ) - 1) / 2) := by
    have hqε_gt : q ^ (((d : ℝ) - 1) / 2) > q ^ ε := by
      have h1 : q ^ (((d : ℝ) + 1) / 2 + ε) < q ^ (d : ℝ) := by
        simpa only [Real.rpow_natCast] using hE.trans_le hE_le_qd
      conv_lhs at h1 => rw [Real.rpow_add hq_pos]
      conv_rhs at h1 =>
        rw [show (d : ℝ) = ((d : ℝ) + 1) / 2 + ((d : ℝ) - 1) / 2 by ring, Real.rpow_add hq_pos]
      exact lt_of_mul_lt_mul_left h1 (Real.rpow_pos_of_pos hq_pos _).le
    have hqε_sq : (512 : ℝ) < (q ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
      have h83 : (8 : ℝ) ^ 3 ≤ x ^ (r + 1) := by
        have h1 : (8 : ℝ) ^ 3 ≤ (8 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact h1.trans (pow_le_pow_left₀ (by norm_num) hx8.le _)
      have h2ε : (q ^ ε) ^ 2 = x ^ (r + 1) := by
        dsimp only [x]; rw [← Real.rpow_natCast (q ^ _), ← Real.rpow_natCast (q ^ _),
          ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
        congr 1; push_cast; field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity]
      have hsq : (q ^ ε) ^ 2 < (q ^ (((d : ℝ) - 1) / 2)) ^ 2 :=
        pow_lt_pow_left₀ hqε_gt (by positivity) (by decide)
      linarith [show (8 : ℝ) ^ 3 = 512 by norm_num]
    exact le_of_sq_le_sq (by linarith : (22 : ℝ) ^ 2 ≤ (q ^ (((d : ℝ) - 1) / 2)) ^ 2)
      (by positivity)
  have hcoll_rew : ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) * (M ^ r / q ^ (r - 1)) ≤
      (((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) * (M ^ (r + 1) / q ^ r) * (Q / M) := by
    have hq_div : q / M ≤ (1 / 22 : ℝ) * (Q / M) := by
      have hid : q = (1 : ℝ) * (Q / q ^ (((d : ℝ) - 1) / 2)) := by
        dsimp only [Q]; rw [rpow_add_one_div_two_eq_mul hq_pos d]
        field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']
      calc q / M = (q ^ (((d : ℝ) - 1) / 2))⁻¹ * (Q / M) := by
            conv_lhs => rw [hid]
            ring
        _ ≤ 22⁻¹ * (Q / M) := mul_le_mul_of_nonneg_right
            (inv_anti₀ (by norm_num : (0 : ℝ) < 22) hqd_lo)
            (div_nonneg (Real.rpow_nonneg hq_pos.le _) hM_pos.le)
        _ = (1 / 22 : ℝ) * (Q / M) := by ring
    calc ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) * (M ^ r / q ^ (r - 1))
        = ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) * (M ^ (r + 1) / q ^ r) * (q / M) := by
          have hq_eq : q ^ r = q ^ (r - 1) * q := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ]
          rw [pow_succ M r, hq_eq]
          field_simp [hM_pos.ne', hq_pos.ne']
      _ ≤ ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) * (M ^ (r + 1) / q ^ r) *
            ((1 / 22 : ℝ) * (Q / M)) := by gcongr
      _ = (((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) * (M ^ (r + 1) / q ^ r) *
            (Q / M) := by ring
  have hcomb : ((5 * (2 : ℝ) ^ r + ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) * (Q / M)) ≤
      8 * eta := by
    have hch : ((r + 1).choose 2 : ℝ) ≤ (r + 1 : ℝ) ^ 2 / 2 := by
      have hn : (r + 1).choose 2 * 2 ≤ (r + 1) ^ 2 := by
        calc (r + 1).choose 2 * 2
            = (r + 1) * r / 2 * 2 := by rw [Nat.choose_two_right, Nat.add_sub_cancel]
          _ ≤ (r + 1) * r := Nat.div_mul_le_self _ 2
          _ ≤ (r + 1) ^ 2 := by nlinarith
      rw [le_div_iff₀ zero_lt_two]
      exact_mod_cast hn
    have hpow2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have hcoef_le : 5 * (2 : ℝ) ^ r + ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22 ≤
        ((440 + (r + 1) ^ 2 : ℕ) : ℝ) / 88 * (2 : ℝ) ^ r := by
      rw [hpow2r]
      have h2nn : 0 ≤ (2 : ℝ) ^ (r - 1) := by positivity
      calc 5 * (2 * (2 : ℝ) ^ (r - 1)) + ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22
          ≤ 5 * (2 * (2 : ℝ) ^ (r - 1)) + ((r + 1 : ℝ) ^ 2 / 2) * (2 : ℝ) ^ (r - 1) / 22 := by
            gcongr
        _ = ((440 + (r + 1) ^ 2 : ℕ) : ℝ) / 88 * (2 * (2 : ℝ) ^ (r - 1)) := by push_cast; ring
    have hsq_coef : (5 * (2 : ℝ) ^ r + ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) ^ 2 ≤
        64 * (8 : ℝ) ^ (r - 1) := by
      have h1 := pow_le_pow_left₀ (by positivity) hcoef_le 2
      have h2 := sq_440_add_sq_le r hr
      calc _ ≤ (((440 + (r + 1) ^ 2 : ℕ) : ℝ) / 88 * (2 : ℝ) ^ r) ^ 2 := h1
        _ = (((440 + (r + 1) ^ 2 : ℕ) : ℝ) ^ 2) / 88 ^ 2 * (4 : ℝ) ^ r := by
            rw [mul_pow, div_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        _ ≤ (8 * 88 ^ 2 * (2 : ℝ) ^ r) / 88 ^ 2 * (4 : ℝ) ^ r := by gcongr
        _ = 64 * (8 : ℝ) ^ (r - 1) := by
            have hid : (2 : ℝ) ^ r * (4 : ℝ) ^ r = (8 : ℝ) ^ r := by rw [← mul_pow]; norm_num
            calc 8 * 88 ^ 2 * (2 : ℝ) ^ r / 88 ^ 2 * (4 : ℝ) ^ r
                = 8 * ((2 : ℝ) ^ r * (4 : ℝ) ^ r) := by field_simp
              _ = 8 * (8 : ℝ) ^ r := by rw [hid]
              _ = 64 * (8 : ℝ) ^ (r - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
                  ring
    have hqm_sq : (Q / M) ^ 2 ≤ (8 : ℝ)⁻¹ ^ (r - 1) * eta ^ 2 := by
      have hid : (q ^ (-ε)) ^ 2 = x⁻¹ ^ (r - 1) * eta ^ 2 := by
        dsimp only [eta, x]
        rw [← Real.rpow_natCast (q ^ (-ε)) 2, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_neg hq_pos.le,
          ← Real.rpow_natCast (q ^ (-(2 * ε / ((r : ℝ) + 1)))) (r - 1),
          ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_natCast (q ^ (-(2 * ε / ((r : ℝ) + 1)))) 2,
          ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
        congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
        field_simp [show ((r : ℝ) + 1) ≠ 0 by positivity]; ring
      have hxr : x⁻¹ ^ (r - 1) ≤ (8 : ℝ)⁻¹ ^ (r - 1) :=
        pow_le_pow_left₀ (by positivity)
          ((inv_lt_inv₀ (by linarith) (by norm_num)).mpr hx8).le _
      calc (Q / M) ^ 2 ≤ (q ^ (-ε)) ^ 2 := pow_le_pow_left₀ (by positivity) hqm 2
        _ = x⁻¹ ^ (r - 1) * eta ^ 2 := hid
        _ ≤ (8 : ℝ)⁻¹ ^ (r - 1) * eta ^ 2 := by gcongr
    have hsq_all :
        ((5 * (2 : ℝ) ^ r + ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) * (Q / M)) ^ 2 ≤
          (8 * eta) ^ 2 := by
      rw [mul_pow]
      calc _ ≤ (64 * (8 : ℝ) ^ (r - 1)) * ((8 : ℝ)⁻¹ ^ (r - 1) * eta ^ 2) :=
            mul_le_mul hsq_coef hqm_sq (by positivity) (by positivity)
        _ = 64 * ((8 : ℝ) ^ (r - 1) * (8 : ℝ)⁻¹ ^ (r - 1)) * eta ^ 2 := by ring
        _ = (8 * eta) ^ 2 := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]; ring
    exact le_of_sq_le_sq hsq_all (by positivity)
  have hdiff_emb : |(n_emb : ℝ) - (n_map : ℝ)| ≤
      ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) * (M ^ r / q ^ (r - 1)) := by
    have hleR : (n_emb : ℝ) ≤ (n_map : ℝ) := by exact_mod_cast hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleR)]; exact hcoll
  have htri := (abs_sub_le (n_emb : ℝ) (n_map : ℝ) (M ^ (r + 1) / q ^ r)).trans
    (add_le_add hdiff_emb hmap)
  refine ⟨hdiff_bd, htri.trans ?_⟩
  calc _ ≤ (((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) * (M ^ (r + 1) / q ^ r) * (Q / M) +
          5 * (2 : ℝ) ^ r * (M ^ (r + 1) / q ^ r) * (Q / M) := add_le_add hcoll_rew le_rfl
    _ = (M ^ (r + 1) / q ^ r) *
          ((5 * (2 : ℝ) ^ r + ((r + 1).choose 2 : ℝ) * (2 : ℝ) ^ (r - 1) / 22) * (Q / M)) := by
        ring
    _ ≤ (M ^ (r + 1) / q ^ r) * (8 * eta) := by gcongr
    _ = 8 * (M ^ (r + 1) / q ^ r) * eta := by ring

private lemma tree_counting_core {V α : Type*} [Finite V] [Fintype α]
    {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ} {q c : ℝ}
    (hq : 2 ≤ q) (hc2 : c ≤ 2) {ε : ℝ} (hε : 0 < ε)
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x)
    (K : α → α → ℝ) (hK1 : ∀ x y, R x y → K x y = 1)
    (hK0 : ∀ x y, ¬R x y → K x y = 0)
    (hbilin : ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      |(∑ x : α, ∑ y : α, f x * g y * K x y) -
          q⁻¹ * l1Norm f * l1Norm g| ≤
        c * q ^ (((d : ℝ) - 1) / 2) * l2Norm f * l2Norm g)
    (E : Finset α) (hE_le_qd : (E.card : ℝ) ≤ q ^ d)
    (hE : q ^ (((d : ℝ) + 1) / 2 + ε) < (E.card : ℝ))
    (pruned : ℝ → Finset α)
    (hpruned_sub : ∀ lam, pruned lam ⊆ E)
    (hpruned_diff : ∀ lam, 1 < lam →
      (E.card : ℝ) - ((pruned lam).card : ℝ) ≤
        (4 / (lam - 1) ^ 2) * (q ^ (d + 1) / (E.card : ℝ) ^ 2) * (E.card : ℝ))
    (hpruned_deg : ∀ lam, ∀ x ∈ pruned lam,
      ({y : α | y ∈ pruned lam ∧ R x y}.ncard : ℝ) ≤ lam * ((E.card : ℝ) / q))
    (hpruned3_one : Nat.card V = 2 →
      |((treeMapSet T (pruned 3) R).ncard : ℝ) - (E.card : ℝ) ^ 2 / q| ≤
        4 * ((E.card : ℝ) ^ 2 / q) * (q ^ (((d : ℝ) + 1) / 2) / (E.card : ℝ)))
    (n_emb : Finset α → ℕ)
    (hn_emb_empty : n_emb ∅ = 0)
    (hn_emb_le : ∀ E', n_emb E' ≤ (treeMapSet T E' R).ncard)
    (hn_emb_coll : ∀ lam, 0 ≤ lam →
      ((treeMapSet T (pruned lam) R).ncard : ℝ) - (n_emb (pruned lam) : ℝ) ≤
        ((r + 1).choose 2 : ℝ) * lam ^ (r - 1) * ((E.card : ℝ) ^ r / q ^ (r - 1))) :
    ∃ E' : Finset α, E' ⊆ E ∧
      ((E.card : ℝ) - (E'.card : ℝ) ≤ 2 * q ^ (-(2 * ε / ((r : ℝ) + 1))) * (E.card : ℝ)) ∧
      |(n_emb E' : ℝ) - (E.card : ℝ) ^ (r + 1) / q ^ r| ≤
        8 * ((E.card : ℝ) ^ (r + 1) / q ^ r) * q ^ (-(2 * ε / ((r : ℝ) + 1))) := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  set M : ℝ := (E.card : ℝ); set Q : ℝ := q ^ (((d : ℝ) + 1) / 2)
  set x : ℝ := q ^ (2 * ε / ((r : ℝ) + 1)); set eta : ℝ := q ^ (-(2 * ε / ((r : ℝ) + 1)))
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith) (by positivity)
  have heta_eq : eta = x⁻¹ := Real.rpow_neg hq_pos.le (2 * ε / ((r : ℝ) + 1))
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq; simp only [pow_zero, Nat.cast_zero, zero_add] at hE_le_qd hE
    have hqpow : 1 < q ^ ((1 : ℝ) / 2 + ε) := Real.one_lt_rpow (by linarith) (by linarith)
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hE.le
  have hqm : Q / M ≤ q ^ (-ε) := rpow_div_card_le_rpow_neg hq_pos hE.le
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨pruned 3, hpruned_sub 3, ?_, ?_⟩
    · have hqm2 : q ^ (d + 1) / M ^ 2 ≤ q ^ (-2 * ε) := pow_div_card_sq_le_rpow_neg hq_pos hE.le
      have hpow_le : q ^ (-2 * ε) ≤ eta := by
        dsimp only [eta]
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num; linarith)
      calc M - ((pruned 3).card : ℝ)
          ≤ (4 / (3 - 1 : ℝ) ^ 2) * q ^ (-2 * ε) * M :=
            (hpruned_diff 3 (by norm_num)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqm2 (by norm_num)) hM_pos.le)
        _ = 1 * q ^ (-2 * ε) * M := by norm_num
        _ ≤ 2 * eta * M := by gcongr; norm_num
    · have h1 := hpruned3_one hV
      have hcoll := hn_emb_coll 3 (by norm_num)
      simp only [Nat.cast_one, Nat.reduceAdd, Nat.choose_self, Nat.sub_self, pow_zero, pow_one,
        mul_one] at hcoll h1 ⊢
      have hq_le_Q : q ≤ Q := by
        dsimp only [Q]
        conv_lhs => rw [← Real.rpow_one q]
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          linarith)
      have hqM : q / M ≤ q ^ (-ε) := (div_le_div_of_nonneg_right hq_le_Q hM_pos.le).trans hqm
      have hcoll_abs : |(n_emb (pruned 3) : ℝ) - ((treeMapSet T (pruned 3) R).ncard : ℝ)| ≤
          (M ^ 2 / q) * (q / M) := by
        have hleR : (n_emb (pruned 3) : ℝ) ≤ ((treeMapSet T (pruned 3) R).ncard : ℝ) := by
          exact_mod_cast hn_emb_le (pruned 3)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleR)]
        exact hcoll.trans_eq (by field_simp [hq_pos.ne', hM_pos.ne'])
      have heta_eq1 : eta = q ^ (-ε) := by dsimp only [eta]; congr 1; norm_num
      have htri := (abs_sub_le (n_emb (pruned 3) : ℝ) ((treeMapSet T (pruned 3) R).ncard : ℝ)
        (M ^ 2 / q)).trans (add_le_add hcoll_abs h1)
      refine htri.trans ?_
      rw [heta_eq1]
      calc (M ^ 2 / q) * (q / M) + 4 * (M ^ 2 / q) * (Q / M)
          ≤ (M ^ 2 / q) * q ^ (-ε) + 4 * (M ^ 2 / q) * q ^ (-ε) := by gcongr
        _ = 5 * (M ^ 2 / q) * q ^ (-ε) := by ring
        _ ≤ 8 * (M ^ 2 / q) * q ^ (-ε) := by gcongr; norm_num
  · by_cases hx2 : x ≤ 2
    · refine ⟨∅, Finset.empty_subset E, ?_, ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
        have h12 : (1 : ℝ) ≤ 2 * eta := by
          rw [heta_eq, ← div_eq_mul_inv, one_le_div (by positivity)]; exact hx2
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h12 hM_pos.le
      · rw [hn_emb_empty, Nat.cast_zero, zero_sub, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ M ^ (r + 1) / q ^ r)]
        have h18 : (1 : ℝ) ≤ 8 * eta := by
          rw [heta_eq, ← div_eq_mul_inv, one_le_div (by positivity)]; linarith
        calc M ^ (r + 1) / q ^ r
            = 1 * (M ^ (r + 1) / q ^ r) := (one_mul _).symm
          _ ≤ (8 * eta) * (M ^ (r + 1) / q ^ r) := by gcongr
          _ = 8 * (M ^ (r + 1) / q ^ r) * eta := by ring
    · have hx2_gt : 2 < x := lt_of_not_ge hx2
      by_cases hx8 : x ≤ 8
      · have hrun : ∀ (lam B : ℝ), 1 < lam → lam ^ r ≤ B →
            2 ≤ x ^ r * (lam - 1) ^ 2 → B - 1 ≤ 8 * eta → 1 ≤ 8 * eta →
            ∃ E' ⊆ E, (M - (E'.card : ℝ) ≤ 2 * eta * M) ∧
              |(n_emb E' : ℝ) - M ^ (r + 1) / q ^ r| ≤ 8 * (M ^ (r + 1) / q ^ r) * eta := by
          intro lam B hlam1 hlamB hfr hup hlo
          have hfr' : 2 ≤ q ^ (2 * ε * (r : ℝ) / ((r : ℝ) + 1)) * (lam - 1) ^ 2 := by
            have hid : q ^ (2 * ε * (r : ℝ) / ((r : ℝ) + 1)) = x ^ r := by
              dsimp only [x]; rw [← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq_pos.le]
              congr 1; ring
            rwa [hid]
          refine ⟨pruned lam, hpruned_sub lam, tree_counting_mid_core hr hV hT hq1 hlam1
            (hpruned_sub lam) R (hpruned_diff lam hlam1) (hpruned_deg lam) hE.le hfr'
            (by linarith) hlo (n_emb (pruned lam)) (by exact_mod_cast hn_emb_le (pruned lam))⟩
        have hlo1 : (1 : ℝ) ≤ 8 * eta := by
          rw [heta_eq, ← div_eq_mul_inv, one_le_div (by positivity)]; exact hx8
        have hr2' : 2 ≤ r := hr2
        rcases eq_or_lt_of_le hr2' with rfl | hr3
        · by_cases hx4 : x ≤ 4
          · have hsq3 : 2 ≤ (2 : ℝ) ^ 2 * (Real.sqrt 3 - 1) ^ 2 := by
              rw [sub_sq, Real.sq_sqrt (by norm_num)]
              have h3 : Real.sqrt 3 ≤ 7 / 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
              nlinarith
            have hfr : 2 ≤ x ^ 2 * (Real.sqrt 3 - 1) ^ 2 :=
              hsq3.trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le_two hx2_gt.le 2) (sq_nonneg _))
            have hup : (Real.sqrt 3) ^ 2 - 1 ≤ 8 * eta := by
              rw [Real.sq_sqrt (by norm_num), heta_eq, ← div_eq_mul_inv,
                le_div_iff₀ (by positivity)]
              linarith
            exact hrun (Real.sqrt 3) ((Real.sqrt 3) ^ 2)
              (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
              le_rfl hfr hup hlo1
          · have hx4_gt : 4 < x := lt_of_not_ge hx4
            have hsq2 : 2 ≤ (4 : ℝ) ^ 2 * (Real.sqrt 2 - 1) ^ 2 := by
              rw [sub_sq, Real.sq_sqrt (by norm_num)]
              have h2 : Real.sqrt 2 ≤ 23 / 16 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
              nlinarith
            have hfr : 2 ≤ x ^ 2 * (Real.sqrt 2 - 1) ^ 2 :=
              hsq2.trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by norm_num) hx4_gt.le 2) (sq_nonneg _))
            have hup : (Real.sqrt 2) ^ 2 - 1 ≤ 8 * eta := by
              rw [Real.sq_sqrt (by norm_num), heta_eq, ← div_eq_mul_inv,
                le_div_iff₀ (by positivity)]
              linarith
            exact hrun (Real.sqrt 2) ((Real.sqrt 2) ^ 2)
              (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)
              le_rfl hfr hup hlo1
        · by_cases hx10 : x ≤ 10 / 3
          · set lam : ℝ := (17 / 5 : ℝ) ^ ((r : ℝ)⁻¹)
            have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
            have hlam1 : 1 < lam := Real.one_lt_rpow (by norm_num) (inv_pos.mpr hr_pos)
            have hlam_pow : lam ^ r = 17 / 5 := by
              dsimp only [lam]
              rw [← Real.rpow_natCast ((17 / 5 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
                inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
            have hfr : 2 ≤ x ^ r * (lam - 1) ^ 2 :=
              (mid_lam_bound_17_5 hr3).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le_two hx2_gt.le r) (sq_nonneg _))
            have hup : (17 / 5 : ℝ) - 1 ≤ 8 * eta := by
              rw [heta_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
            exact hrun lam (17 / 5) hlam1 hlam_pow.le hfr hup hlo1
          · have hx10_gt : 10 / 3 < x := lt_of_not_ge hx10
            set lam : ℝ := (2 : ℝ) ^ ((r : ℝ)⁻¹)
            have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
            have hlam1 : 1 < lam := Real.one_lt_rpow one_lt_two (inv_pos.mpr hr_pos)
            have hlam_pow : lam ^ r = 2 := by
              dsimp only [lam]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
                inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
            have hfr : 2 ≤ x ^ r * (lam - 1) ^ 2 :=
              (mid_lam_bound_2 hr3).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by norm_num) hx10_gt.le r) (sq_nonneg _))
            have hup : (2 : ℝ) - 1 ≤ 8 * eta := by
              rw [heta_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
            exact hrun lam 2 hlam1 hlam_pow.le hfr hup hlo1
      · have hx8_gt : 8 < x := lt_of_not_ge hx8
        have hdiff2 : M - ((pruned 2).card : ℝ) ≤ 4 * (q ^ (d + 1) / M ^ 2) * M := by
          simpa only [show (4 / (2 - 1 : ℝ) ^ 2) = 4 by norm_num] using hpruned_diff 2 one_lt_two
        have hmap2 := abs_treeMapSet_pruned2_sub_le hR K hK1 hK0 hq1 hc2 (hpruned_sub 2)
          hdiff2 (hpruned_deg 2) hbilin hr2 hE hx8_gt hT hV
        refine ⟨pruned 2, hpruned_sub 2, tree_counting_large_regime hr2 hq hε hE_le_qd
          hE hx8_gt hdiff2 hmap2 (hn_emb_coll 2 zero_le_two) (hn_emb_le (pruned 2))⟩

private lemma card_finset_vec_le_pow {F : Type*} [Fintype F] {d : ℕ} (E : Finset (Fin d → F)) :
    (E.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
  have hle : E.card ≤ Fintype.card (Fin d → F) := Finset.card_le_univ E
  rw [Fintype.card_fun, Fintype.card_fin] at hle
  exact_mod_cast hle

private lemma treeEmbedding_empty_eq_zero {V α : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (P : (V → α) → Prop) :
    {σ : V → α | (∀ v, σ v ∈ (∅ : Finset α)) ∧ P σ ∧ Function.Injective σ}.ncard = 0 := by
  have v₀ : V := hT.connected.nonempty.some
  rw [show {σ : V → α | (∀ v, σ v ∈ (∅ : Finset α)) ∧ P σ ∧ Function.Injective σ} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ Finset.notMem_empty (σ v₀) (hσ.1 v₀),
    Set.ncard_empty]

/-- **Tree-embedding theorem (, `main.tex:232-242`) for the distance graph**:
for any tree `T` on `V` with `r ≥ 1` edges, `ε > 0`, `ringChar F ≠ 2`, `t ≠ 0`, and
`|F| ^ ((d + 1) / 2 + ε) < |E|`, there exists a subset `E' ⊆ E` with
`|E \ E'| ≤ 2 |F| ^ (-2ε/(r+1)) |E|` such that the injective embedding count
`n_T = distTreeEmbeddingCount T E' t` satisfies
`|n_T - |E|^(r+1)/|F|^r| ≤ 8 * (|E|^(r+1)/|F|^r) * |F|^(-2ε/(r+1))`. -/
theorem dist_tree_counting {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ}
    {F : Type*} [Field F] [Fintype F] (hchar : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F)) {ε : ℝ} (hε : 0 < ε)
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) < (E.card : ℝ)) :
    ∃ E' : Finset (Fin d → F), E' ⊆ E ∧
      ((E.card : ℝ) - (E'.card : ℝ) ≤
        2 * (Fintype.card F : ℝ) ^ (-(2 * ε / ((r : ℝ) + 1))) * (E.card : ℝ)) ∧
      |(distTreeEmbeddingCount T E' t : ℝ) -
          (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r| ≤
        8 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
          (Fintype.card F : ℝ) ^ (-(2 * ε / ((r : ℝ) + 1))) := by
  classical
  have hd : 1 ≤ d := one_le_d_of_card_gt hε hE
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  refine tree_counting_core hr hV hT hq2 le_rfl hε (fun _ _ h ↦ by rwa [sqDist_comm])
    (distKernel t) (fun _ _ h ↦ distKernel_of_eq h) (fun _ _ h ↦ distKernel_of_ne h)
    (fun _ _ hf hg ↦ abs_sum_distKernel_sub_le hchar hd ht hf hg) E (card_finset_vec_le_pow E) hE
    (fun lam ↦ prunedDistSet E t lam) (fun lam ↦ prunedDistSet_subset E t lam)
    (fun lam hlam ↦ card_sub_prunedDistSet_le_sq hchar hd ht E hlam (lt_trans (by positivity) hE))
    (fun lam ↦ ncard_prunedDistSet_neighbor_le E t lam)
    (fun hV2 ↦ by
      rw [treeMapSet_def, ← distTreeMapCount_def]
      exact abs_distTreeMapCount_pruned3_sub_le_one hV2 hT hd hchar ht E
        (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hE.le))
    (fun E' ↦ distTreeEmbeddingCount T E' t)
    (by rw [distTreeEmbeddingCount_def]; exact treeEmbedding_empty_eq_zero hT _)
    (fun E' ↦ by
      rw [treeMapSet_def, ← distTreeMapCount_def]
      exact distTreeEmbeddingCount_le_distTreeMapCount T E' t)
    (fun lam hlam ↦ by
      rw [treeMapSet_def, ← distTreeMapCount_def]
      exact distTreeMapCount_sub_distTreeEmbeddingCount_le hr hV hT t E hlam)

/-- **Tree-embedding theorem (, `main.tex:232-242`) for the dot-product
graph**: for any tree `T` on `V` with `r ≥ 1` edges, `ε > 0`, `t ≠ 0`, and
`|F| ^ ((d + 1) / 2 + ε) < |E|`, there exists a subset `E' ⊆ E` with
`|E \ E'| ≤ 2 |F| ^ (-2ε/(r+1)) |E|` such that the injective embedding count
`n_T = prodTreeEmbeddingCount T E' t` satisfies
`|n_T - |E|^(r+1)/|F|^r| ≤ 8 * (|E|^(r+1)/|F|^r) * |F|^(-2ε/(r+1))`. -/
theorem prod_tree_counting {V : Type*} [Finite V] {T : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hV : Nat.card V = r + 1) (hT : T.IsTree) {d : ℕ}
    {F : Type*} [Field F] [Fintype F] {t : F} (ht : t ≠ 0)
    (E : Finset (Fin d → F)) {ε : ℝ} (hε : 0 < ε)
    (hE : (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2 + ε) < (E.card : ℝ)) :
    ∃ E' : Finset (Fin d → F), E' ⊆ E ∧
      ((E.card : ℝ) - (E'.card : ℝ) ≤
        2 * (Fintype.card F : ℝ) ^ (-(2 * ε / ((r : ℝ) + 1))) * (E.card : ℝ)) ∧
      |(prodTreeEmbeddingCount T E' t : ℝ) -
          (E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r| ≤
        8 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r) *
          (Fintype.card F : ℝ) ^ (-(2 * ε / ((r : ℝ) + 1))) := by
  classical
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  refine tree_counting_core hr hV hT hq2 one_le_two hε (fun _ _ h ↦ by rwa [dotProduct_comm])
    (prodKernel t) (fun _ _ h ↦ prodKernel_of_eq h) (fun _ _ h ↦ prodKernel_of_ne h)
    (fun _ _ hf hg ↦ (abs_sum_prodKernel_sub_le ht hf hg).trans_eq (by ring))
    E (card_finset_vec_le_pow E) hE
    (fun lam ↦ prunedProdSet E t lam) (fun lam ↦ prunedProdSet_subset E t lam)
    (fun lam hlam ↦ (card_sub_prunedProdSet_le_sq ht E hlam
      (lt_trans (by positivity) hE)).trans (by gcongr; norm_num))
    (fun lam ↦ ncard_prunedProdSet_neighbor_le E t lam)
    (fun hV2 ↦ by
      rw [treeMapSet_def, ← prodTreeMapCount_def]
      exact abs_prodTreeMapCount_pruned3_sub_le_one hV2 hT ht E
        (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hE.le))
    (fun E' ↦ prodTreeEmbeddingCount T E' t)
    (by rw [prodTreeEmbeddingCount_def]; exact treeEmbedding_empty_eq_zero hT _)
    (fun E' ↦ by
      rw [treeMapSet_def, ← prodTreeMapCount_def]
      exact prodTreeEmbeddingCount_le_prodTreeMapCount T E' t)
    (fun lam hlam ↦ by
      rw [treeMapSet_def, ← prodTreeMapCount_def]
      exact prodTreeMapCount_sub_prodTreeEmbeddingCount_le hr hV hT t E hlam)

end TreeCountingTheorem

end Papers.arxiv_2101_00748
