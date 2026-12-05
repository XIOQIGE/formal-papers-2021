module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Qinghui Liu, Zhiyi Tang
- Title: "A note on circular wirelength for hypercubes"
- Source: arXiv:2108.08177 (v1), https://arxiv.org/abs/2108.08177
  (published DOI: 10.1007/s10473-023-0223-3)
- Copyright: Copyright (c) 2021 Qinghui Liu, Zhiyi Tang (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0 Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- Modifications: This Lean 4 formalization is an AI-generated adaptation modified
  from the arXiv preprint above.
- Non-endorsement: Nothing in this formalization implies endorsement by the
  original authors or licensors.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Dist

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Circular-Continuous Sequences and V-Rearrangement

This module develops the combinatorial sequence modification and rearrangement theory used in the
final step of the circular wirelength proof for hypercubes. Given a circular-continuous sequence
of hypercube subset types on `Fin (4 * K)` whose cyclic windows of length `2 * K` all attain the
cap `K`, clamping to `K`, rearranging into antipodal `K`-anchors via V-plateau excursions, and
bounding each half-circle excursion against the Gray-code model sequence establishes that the
Gray-code type profile minimizes total cut weight.

## Main declarations

* `Papers.arxiv_2108_08177.IsCircularContinuous`: predicate asserting that cyclically adjacent
  entries of a sequence `Fin M → ℕ` have distance at most `1`, with
  `Papers.arxiv_2108_08177.isCircularContinuous_def` and
  `Papers.arxiv_2108_08177.isCircularContinuous_iff`.
* `Papers.arxiv_2108_08177.IsCircularContinuous.min_const`: clamping a circular-continuous
  sequence above by a constant `K` preserves circular continuity.
* `Papers.arxiv_2108_08177.exists_eq_of_nat_dist_le_one`: discrete intermediate-value theorem
  on finite paths with step size at most `1`.
* `Papers.arxiv_2108_08177.exists_lt_gt_eq_of_nat_dist_le_one`: two-sided interior attainment
  for paths anchored at `K` on both ends with an interior dip to `m`.
* `Papers.arxiv_2108_08177.grayTypeModel`: the 0-indexed Gray-code model type sequence on
  `Fin (4 * K)`, with `Papers.arxiv_2108_08177.grayTypeModel_def`,
  `Papers.arxiv_2108_08177.grayTypeModel_mk_zero`,
  `Papers.arxiv_2108_08177.grayTypeModel_le`,
  `Papers.arxiv_2108_08177.isCircularContinuous_grayTypeModel`,
  `Papers.arxiv_2108_08177.grayTypeModel_satisfies_circularContinuous_hyps`, and
  `Papers.arxiv_2108_08177.sum_weight_grayTypeModel`.
* `Papers.arxiv_2108_08177.exists_perm_isCircularContinuous_antipodal`: existence of a
  permutation placing `K` at antipodal indices `0` and `2 * K` while preserving circular
  continuity.
* `Papers.arxiv_2108_08177.sum_circularContinuous_ge_grayTypeModel`: full-circle V-rearrangement
  inequality lower-bounding the weight sum of any window-spanning circular-continuous sequence by
  that of `Papers.arxiv_2108_08177.grayTypeModel`, with joint-hypothesis non-vacuity witnesses
  `Papers.arxiv_2108_08177.grayTypeModel_satisfies_circularContinuous_hyps` and
  `Papers.arxiv_2108_08177.nonvacuity_circularContinuous_two`.

## Source correspondence

* Proof of Theorem 1.1 (`\label{key}`, lines 1148–1276 of `arXiv:2108.08177v1`), together with
  Proposition 2.5 and the Gray-code type profile.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08177

/-! ### Part 1: Circular-continuous sequences and discrete intermediate values -/

/-- A finite sequence `t : Fin M → ℕ` is circular continuous if cyclically adjacent entries differ
by at most `1`. -/
def IsCircularContinuous {M : ℕ} (t : Fin M → ℕ) : Prop :=
  ∀ (i j : Fin M), j.val = (i.val + 1) % M → Nat.dist (t i) (t j) ≤ 1

theorem isCircularContinuous_def {M : ℕ} (t : Fin M → ℕ) :
    IsCircularContinuous t =
      ∀ (i j : Fin M), j.val = (i.val + 1) % M → Nat.dist (t i) (t j) ≤ 1 := by
  rfl

@[simp, grind =]
theorem isCircularContinuous_iff {M : ℕ} {t : Fin M → ℕ} :
    IsCircularContinuous t ↔
      ∀ (i j : Fin M), j.val = (i.val + 1) % M → Nat.dist (t i) (t j) ≤ 1 := by
  rfl

private lemma nat_dist_le_one_iff {a b : ℕ} :
    Nat.dist a b ≤ 1 ↔ a ≤ b + 1 ∧ b ≤ a + 1 := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right h]; omega

private lemma nat_dist_min_right_le (a b K : ℕ) :
    Nat.dist (min a K) (min b K) ≤ Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le (min_le_min_right K h), Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_eq_sub_of_le_right (min_le_min_right K h), Nat.dist_eq_sub_of_le_right h]; omega

/-- Clamping every entry of a circular-continuous sequence above by `K` preserves circular
continuity. -/
theorem IsCircularContinuous.min_const {M : ℕ} {t : Fin M → ℕ}
    (ht : IsCircularContinuous t) (K : ℕ) :
    IsCircularContinuous (fun i ↦ min (t i) K) := by
  rw [isCircularContinuous_iff] at ht ⊢
  exact fun i j hij ↦ (nat_dist_min_right_le (t i) (t j) K).trans (ht i j hij)

/-- Discrete intermediate-value theorem on a finite path: if consecutive entries of
`a : Fin (L + 1) → ℕ` differ by at most `1`, then every integer `v` between `a 0` and
`a (Fin.last L)` is attained at some index. -/
theorem exists_eq_of_nat_dist_le_one {L : ℕ} {a : Fin (L + 1) → ℕ}
    (ha : ∀ i : Fin L, Nat.dist (a i.castSucc) (a i.succ) ≤ 1) {v : ℕ}
    (hv : min (a 0) (a (Fin.last L)) ≤ v ∧ v ≤ max (a 0) (a (Fin.last L))) :
    ∃ i : Fin (L + 1), a i = v := by
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast] at hv
    omega
  | succ L ih =>
    by_cases hvL : a (Fin.last (L + 1)) = v
    · exact ⟨Fin.last (L + 1), hvL⟩
    · let a' : Fin (L + 1) → ℕ := fun i ↦ a i.castSucc
      have hstep : Nat.dist (a' (Fin.last L)) (a (Fin.last (L + 1))) ≤ 1 := by
        simpa [a', Fin.succ_last] using ha (Fin.last L)
      rw [nat_dist_le_one_iff] at hstep
      have hv' : min (a' 0) (a' (Fin.last L)) ≤ v ∧ v ≤ max (a' 0) (a' (Fin.last L)) := by
        change min (a 0) (a' (Fin.last L)) ≤ v ∧ v ≤ max (a 0) (a' (Fin.last L))
        rcases le_total (a 0) (a (Fin.last (L + 1))) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hv; omega
        · rw [min_eq_right hle, max_eq_left hle] at hv; omega
      have ha' : ∀ i : Fin L, Nat.dist (a' i.castSucc) (a' i.succ) ≤ 1 := by
        intro i
        have hidx : i.succ.castSucc = i.castSucc.succ := by ext; simp
        change Nat.dist (a i.castSucc.castSucc) (a i.succ.castSucc) ≤ 1
        rw [hidx]
        exact ha i.castSucc
      obtain ⟨i, hi⟩ := ih (a := a') ha' hv'
      exact ⟨i.castSucc, hi⟩

/-- If consecutive entries of `a : Fin (L + 1) → ℕ` differ by at most `1`, both endpoints equal
`K`, and an interior index `i₀` attains `m`, then every integer `v` with `m < v < K` is attained at
two interior indices `i₁ < i₀ < i₂`. -/
theorem exists_lt_gt_eq_of_nat_dist_le_one {L K m : ℕ} {a : Fin (L + 1) → ℕ}
    (ha : ∀ i : Fin L, Nat.dist (a i.castSucc) (a i.succ) ≤ 1)
    (ha0 : a 0 = K) (haL : a (Fin.last L) = K)
    {i₀ : Fin (L + 1)} (hi₀_pos : 0 < i₀.val) (hi₀_lt : i₀.val < L) (hai₀ : a i₀ = m)
    {v : ℕ} (hmv : m < v) (hvK : v < K) :
    ∃ i₁ i₂ : Fin (L + 1),
      0 < i₁.val ∧ i₁ < i₀ ∧ i₀ < i₂ ∧ i₂.val < L ∧ a i₁ = v ∧ a i₂ = v := by
  let b₁ : Fin (i₀.val + 1) → ℕ := fun j ↦ a ⟨j.val, by omega⟩
  have hb₁_step : ∀ j : Fin i₀.val, Nat.dist (b₁ j.castSucc) (b₁ j.succ) ≤ 1 := by
    intro j
    let idx : Fin L := ⟨j.val, by omega⟩
    have h1 : b₁ j.castSucc = a idx.castSucc := by congr 1
    have h2 : b₁ j.succ = a idx.succ := by congr 1
    rw [h1, h2]
    exact ha idx
  have hb₁_0 : b₁ 0 = K := by simpa [b₁] using ha0
  have hb₁_last : b₁ (Fin.last i₀.val) = m := by simpa [b₁] using hai₀
  obtain ⟨j₁, hj₁⟩ := exists_eq_of_nat_dist_le_one (a := b₁) hb₁_step
    (v := v) (by rw [hb₁_0, hb₁_last]; omega)
  let R := L - i₀.val
  let b₂ : Fin (R + 1) → ℕ := fun j ↦ a ⟨i₀.val + j.val, by omega⟩
  have hb₂_step : ∀ j : Fin R, Nat.dist (b₂ j.castSucc) (b₂ j.succ) ≤ 1 := by
    intro j
    let idx : Fin L := ⟨i₀.val + j.val, by omega⟩
    have h1 : b₂ j.castSucc = a idx.castSucc := by congr 1
    have h2 : b₂ j.succ = a idx.succ := by congr 1
    rw [h1, h2]
    exact ha idx
  have hb₂_0 : b₂ 0 = m := by simpa [b₂] using hai₀
  have hb₂_last : b₂ (Fin.last R) = K := by
    have hLR : (⟨i₀.val + R, by omega⟩ : Fin (L + 1)) = Fin.last L := by ext; dsimp [R]; omega
    simpa [b₂, hLR] using haL
  obtain ⟨j₂, hj₂⟩ := exists_eq_of_nat_dist_le_one (a := b₂) hb₂_step
    (v := v) (by rw [hb₂_0, hb₂_last]; omega)
  have hj₁_eq : a ⟨j₁.val, by omega⟩ = v := hj₁
  have hj₂_eq : a ⟨i₀.val + j₂.val, by omega⟩ = v := hj₂
  have hj₁_ne0 : j₁.val ≠ 0 := fun h0 ↦ by
    have : a ⟨j₁.val, by omega⟩ = a 0 := congrArg a (Fin.ext h0)
    omega
  have hj₁_nei₀ : j₁.val ≠ i₀.val := fun heq ↦ by
    have : a ⟨j₁.val, by omega⟩ = a i₀ := congrArg a (Fin.ext heq)
    omega
  have hj₂_ne0 : j₂.val ≠ 0 := fun h0 ↦ by
    have : a ⟨i₀.val + j₂.val, by omega⟩ = a i₀ := congrArg a (Fin.ext (by dsimp; omega))
    omega
  have hi₂_neL : i₀.val + j₂.val ≠ L := fun hL ↦ by
    have : a ⟨i₀.val + j₂.val, by omega⟩ = a (Fin.last L) := congrArg a (Fin.ext hL)
    omega
  have hj₁_lt := j₁.isLt
  have hj₂_lt : j₂.val < L - i₀.val + 1 := j₂.isLt
  refine ⟨⟨j₁.val, by omega⟩, ⟨i₀.val + j₂.val, by omega⟩,
    by dsimp; omega, ?_, ?_, by dsimp; omega, hj₁_eq, hj₂_eq⟩
  · change j₁.val < i₀.val; omega
  · change i₀.val < i₀.val + j₂.val; omega

/-! ### Part 2: The Gray-code model sequence -/

/-- The 0-indexed Gray-code model sequence on `Fin (4 * K)`, making two V-shaped excursions from
`K` down to `0` and back toward `K`. -/
def grayTypeModel (K : ℕ) (i : Fin (4 * K)) : ℕ :=
  if i.val ≤ K then K - i.val
  else if i.val ≤ 2 * K then i.val - K
  else if i.val ≤ 3 * K then 3 * K - i.val
  else i.val - 3 * K

theorem grayTypeModel_def (K : ℕ) (i : Fin (4 * K)) :
    grayTypeModel K i =
      if i.val ≤ K then K - i.val
      else if i.val ≤ 2 * K then i.val - K
      else if i.val ≤ 3 * K then 3 * K - i.val
      else i.val - 3 * K := by
  rfl

@[simp, grind =]
theorem grayTypeModel_mk_zero {K : ℕ} (h : 0 < 4 * K) :
    grayTypeModel K ⟨0, h⟩ = K := by
  simp [grayTypeModel_def]

/-- For `1 ≤ K`, every entry of `grayTypeModel K` is bounded above by `K`. -/
theorem grayTypeModel_le {K : ℕ} (hK : 1 ≤ K) (i : Fin (4 * K)) :
    grayTypeModel K i ≤ K := by
  rcases Nat.exists_eq_add_of_le' hK with ⟨K', rfl⟩
  rw [grayTypeModel_def]
  have hi := i.isLt
  split_ifs <;> omega

private lemma grayTypeModel_eq_dist_mod {K : ℕ} (hK : 1 ≤ K) (i : Fin (4 * K)) :
    grayTypeModel K i = Nat.dist (i.val % (2 * K)) K := by
  have hi := i.isLt
  by_cases h2 : i.val < 2 * K
  · rw [Nat.mod_eq_of_lt h2, grayTypeModel_def]
    split_ifs with h1
    · rw [Nat.dist_eq_sub_of_le h1]
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
    · omega
    · omega
  · have hmod : i.val % (2 * K) = i.val - 2 * K := by
      have heq : i.val = (i.val - 2 * K) + 2 * K := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, grayTypeModel_def]
    split_ifs with h1 h2' h3
    · omega
    · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega

/-- For `1 ≤ K`, the Gray-code model sequence `grayTypeModel K` is circular continuous. -/
theorem isCircularContinuous_grayTypeModel {K : ℕ} (hK : 1 ≤ K) :
    IsCircularContinuous (grayTypeModel K) := by
  rw [isCircularContinuous_iff]
  intro i j hij
  rw [grayTypeModel_eq_dist_mod hK i, grayTypeModel_eq_dist_mod hK j, hij]
  have hmod2 : ((i.val + 1) % (4 * K)) % (2 * K) = (i.val + 1) % (2 * K) :=
    Nat.mod_mod_of_dvd _ ⟨2, by omega⟩
  rw [hmod2]
  let r := i.val % (2 * K)
  have hr : r < 2 * K := Nat.mod_lt _ (by omega)
  have hstep : (i.val + 1) % (2 * K) = (r + 1) % (2 * K) := by
    rw [Nat.add_mod i.val 1, Nat.add_mod r 1,
      show r % (2 * K) = i.val % (2 * K) from Nat.mod_mod _ _]
  rw [show i.val % (2 * K) = r from rfl, hstep]
  by_cases hr_last : r + 1 = 2 * K
  · have hinner : Nat.dist r K = r - K := Nat.dist_eq_sub_of_le_right (by omega)
    rw [hr_last, Nat.mod_self, Nat.dist_zero_left, hinner, nat_dist_le_one_iff]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), nat_dist_le_one_iff]
    rcases le_or_gt (r + 1) K with h1 | h1
    · rw [Nat.dist_eq_sub_of_le (by omega), Nat.dist_eq_sub_of_le h1]; omega
    · rcases le_or_gt r K with h2 | h2
      · have hrK : r = K := by omega
        rw [hrK, Nat.dist_self, Nat.dist_eq_sub_of_le_right (by omega)]; omega
      · rw [Nat.dist_eq_sub_of_le_right h2.le, Nat.dist_eq_sub_of_le_right (by omega)]; omega

/-- For `1 ≤ K`, the Gray-code model sequence `grayTypeModel K` is circular continuous, bounded
above by `K`, and attains `K` within every cyclic window of length `2 * K`. -/
theorem grayTypeModel_satisfies_circularContinuous_hyps {K : ℕ} (hK : 1 ≤ K) :
    IsCircularContinuous (grayTypeModel K) ∧
      (∀ i, grayTypeModel K i ≤ K) ∧
      (∀ i : Fin (4 * K),
        ∃ d < 2 * K, grayTypeModel K ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ = K) := by
  refine ⟨isCircularContinuous_grayTypeModel hK, grayTypeModel_le hK, ?_⟩
  intro i
  have hi := i.isLt
  by_cases hi0 : i.val = 0
  · refine ⟨0, by omega, ?_⟩
    have hidx : (⟨(i.val + 0) % (4 * K), Nat.mod_lt _ (by omega)⟩ : Fin (4 * K)) =
        ⟨0, by omega⟩ := by
      ext; dsimp; rw [hi0, Nat.zero_mod]
    rw [hidx, grayTypeModel_mk_zero]
  · by_cases hi2 : i.val ≤ 2 * K
    · refine ⟨2 * K - i.val, by omega, ?_⟩
      rw [grayTypeModel_eq_dist_mod hK]
      dsimp
      have hmod1 : (i.val + (2 * K - i.val)) % (4 * K) = 2 * K := by
        rw [show i.val + (2 * K - i.val) = 2 * K by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, Nat.mod_self, Nat.dist_zero_left]
    · refine ⟨4 * K - i.val, by omega, ?_⟩
      have hidx : (⟨(i.val + (4 * K - i.val)) % (4 * K), Nat.mod_lt _ (by omega)⟩ : Fin (4 * K)) =
          ⟨0, by omega⟩ := by
        ext; dsimp
        rw [show i.val + (4 * K - i.val) = 4 * K by omega, Nat.mod_self]
      rw [hidx, grayTypeModel_mk_zero]

private lemma sum_Ico_dist_K {K : ℕ} (hK : 1 ≤ K) (w : ℕ → ℕ) :
    (∑ x ∈ Finset.Ico 0 (2 * K), w (Nat.dist x K)) =
      w K + 2 * (∑ t ∈ Finset.Ico 1 K, w t) + w 0 := by
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le K) (by omega : K ≤ 2 * K)]
  have hleft : (∑ x ∈ Finset.Ico 0 K, w (Nat.dist x K)) =
      w K + ∑ t ∈ Finset.Ico 1 K, w t := by
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hK, Nat.Ico_succ_singleton 0,
      Finset.sum_singleton, Nat.dist_zero_left]
    congr 1
    refine Finset.sum_nbij' (fun x ↦ K - x) (fun t ↦ K - t) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
    · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
    · intro x hx; rw [Finset.mem_Ico] at hx; omega
    · intro t ht; rw [Finset.mem_Ico] at ht; omega
    · intro x hx; rw [Finset.mem_Ico] at hx; rw [Nat.dist_eq_sub_of_le hx.2.le]
  have hright : (∑ x ∈ Finset.Ico K (2 * K), w (Nat.dist x K)) =
      w 0 + ∑ t ∈ Finset.Ico 1 K, w t := by
    rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ K) (by omega : K + 1 ≤ 2 * K),
      Nat.Ico_succ_singleton K, Finset.sum_singleton, Nat.dist_self]
    congr 1
    refine Finset.sum_nbij' (fun x ↦ x - K) (fun t ↦ K + t) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
    · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
    · intro x hx; rw [Finset.mem_Ico] at hx; omega
    · intro t ht; rw [Finset.mem_Ico] at ht; omega
    · intro x hx; rw [Finset.mem_Ico] at hx; rw [Nat.dist_eq_sub_of_le_right (by omega)]
  rw [hleft, hright]
  omega

private lemma sum_fin_four_mul {K : ℕ} (f : Fin (4 * K) → ℕ) :
    (∑ i : Fin (4 * K), f i) =
      (∑ j : Fin (2 * K), f ⟨j.val, by omega⟩) +
      (∑ j : Fin (2 * K), f ⟨2 * K + j.val, by omega⟩) := by
  rw [← (finCongr (by omega : 2 * K + 2 * K = 4 * K)).sum_comp f, Fin.sum_univ_add]
  rfl

/-- For `1 ≤ K`, the exact weight sum of `grayTypeModel K` under any weight function `w : ℕ → ℕ`
counts `K` twice, `0` twice, and each intermediate value `1 ≤ t < K` four times. -/
theorem sum_weight_grayTypeModel {K : ℕ} (hK : 1 ≤ K) (w : ℕ → ℕ) :
    (∑ i : Fin (4 * K), w (grayTypeModel K i)) =
      2 * w K + 4 * (∑ t ∈ Finset.Ico 1 K, w t) + 2 * w 0 := by
  have hcongr : ∀ i : Fin (4 * K), w (grayTypeModel K i) = w (Nat.dist (i.val % (2 * K)) K) :=
    fun i ↦ congrArg w (grayTypeModel_eq_dist_mod hK i)
  simp_rw [hcongr]
  rw [sum_fin_four_mul]
  have h1 : (∑ j : Fin (2 * K), w (Nat.dist (j.val % (2 * K)) K)) =
      ∑ x ∈ Finset.Ico 0 (2 * K), w (Nat.dist x K) := by
    have hj : ∀ j : Fin (2 * K), w (Nat.dist (j.val % (2 * K)) K) = w (Nat.dist j.val K) :=
      fun j ↦ by rw [Nat.mod_eq_of_lt j.isLt]
    simp_rw [hj, Fin.sum_univ_eq_sum_range (fun x ↦ w (Nat.dist x K)), Finset.range_eq_Ico]
  have h2 : (∑ j : Fin (2 * K), w (Nat.dist ((2 * K + j.val) % (2 * K)) K)) =
      ∑ x ∈ Finset.Ico 0 (2 * K), w (Nat.dist x K) := by
    have hj : ∀ j : Fin (2 * K),
        w (Nat.dist ((2 * K + j.val) % (2 * K)) K) = w (Nat.dist j.val K) :=
      fun j ↦ by rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    simp_rw [hj, Fin.sum_univ_eq_sum_range (fun x ↦ w (Nat.dist x K)), Finset.range_eq_Ico]
  rw [h1, h2, sum_Ico_dist_K hK w]
  omega

/-! ### Part 3: Antipodal circular-continuous permutation via V-plateau excursions -/

private lemma isChain_replicate_nat_dist (n x : ℕ) :
    (List.replicate n x).IsChain (fun a b ↦ Nat.dist a b ≤ 1) := by
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    refine ih.cons fun y hy ↦ ?_
    have hmem : y ∈ List.replicate n x := List.mem_of_head? hy
    rw [(List.mem_replicate.mp hmem).2]
    simp

private lemma head?_replicate_pos {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (List.replicate n a).head? = some a := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  simp [List.replicate_succ]

private lemma getLast?_replicate_pos {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (List.replicate n a).getLast? = some a := by
  have hne : List.replicate n a ≠ [] := by simp [Nat.ne_of_gt hn]
  rw [List.getLast?_eq_some_getLast hne]
  exact congrArg some (List.mem_replicate.mp (List.getLast_mem hne)).2

/-- Recursive V-plateau loop starting at `m + n + 1`, stepping down to `m`, and returning to
`m + n`. -/
private def vLoopAux (m : ℕ) : ℕ → (ℕ → ℕ) → List ℕ
  | 0, c => List.replicate (c (m + 1)) (m + 1) ++ List.replicate (c m) m
  | n + 1, c =>
    List.replicate (c (m + n + 2)) (m + n + 2) ++
      vLoopAux m n (fun t ↦ if t = m + n + 1 then c t - 1 else c t) ++ [m + n + 1]

private lemma vLoopAux_spec (m : ℕ) :
    ∀ (n : ℕ) (c : ℕ → ℕ), 1 ≤ c (m + n + 1) → 1 ≤ c m →
      (∀ t, m < t → t < m + n + 1 → 2 ≤ c t) →
      (vLoopAux m n c).head? = some (m + n + 1) ∧
      (vLoopAux m n c).getLast? = some (m + n) ∧
      (vLoopAux m n c).IsChain (fun a b ↦ Nat.dist a b ≤ 1) ∧
      (∀ x, (vLoopAux m n c).count x = if m ≤ x ∧ x ≤ m + n + 1 then c x else 0)
  | 0, c, hcK, hcm, _ => by
    have hrep₁ : List.replicate (c (m + 1)) (m + 1) ≠ [] := by simp [Nat.ne_of_gt hcK]
    have hrep₀ : List.replicate (c m) m ≠ [] := by simp [Nat.ne_of_gt hcm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [vLoopAux, List.head?_append_of_ne_nil _ hrep₁, head?_replicate_pos hcK]
    · simp [vLoopAux, List.getLast?_append_of_ne_nil _ hrep₀, getLast?_replicate_pos hcm]
    · dsimp [vLoopAux]
      refine (isChain_replicate_nat_dist _ _).append (isChain_replicate_nat_dist _ _) ?_
      intro x hx y hy
      rw [getLast?_replicate_pos hcK, Option.mem_def, Option.some.injEq] at hx
      rw [head?_replicate_pos hcm, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy, nat_dist_le_one_iff]; omega
    · intro x; dsimp [vLoopAux]
      rw [List.count_append, List.count_replicate, List.count_replicate]; simp only [beq_iff_eq]
      by_cases hx1 : x = m + 1
      · subst hx1; split_ifs <;> omega
      · by_cases hx0 : x = m
        · subst hx0; split_ifs <;> omega
        · split_ifs <;> omega
  | n + 1, c, hcK, hcm, hmid => by
    let c' : ℕ → ℕ := fun t ↦ if t = m + n + 1 then c t - 1 else c t
    have hc'K : 1 ≤ c' (m + n + 1) := by
      have := hmid (m + n + 1) (by omega) (by omega); dsimp [c']; split_ifs <;> omega
    have hc'm : 1 ≤ c' m := by dsimp [c']; split_ifs <;> omega
    have hc'mid : ∀ t, m < t → t < m + n + 1 → 2 ≤ c' t := by
      intro t h1 h2; have := hmid t h1 (by omega); dsimp [c']; split_ifs <;> omega
    obtain ⟨ih_hd, ih_last, ih_ch, ih_cnt⟩ := vLoopAux_spec m n c' hc'K hc'm hc'mid
    have hcK' : 1 ≤ c (m + n + 2) := by
      simpa [show m + n + 2 = m + (n + 1) + 1 by omega] using hcK
    have hrepK : List.replicate (c (m + n + 2)) (m + n + 2) ≠ [] := by simp [Nat.ne_of_gt hcK']
    have hinner_ne : vLoopAux m n c' ≠ [] := fun hnil ↦ by simp [hnil] at ih_hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [vLoopAux]
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hrepK, head?_replicate_pos hcK']; rfl
    · dsimp [vLoopAux]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      congr 1
    · dsimp [vLoopAux]
      have hch12 : (List.replicate (c (m + n + 2)) (m + n + 2) ++ vLoopAux m n c').IsChain
          (fun a b ↦ Nat.dist a b ≤ 1) := by
        refine (isChain_replicate_nat_dist _ _).append ih_ch fun x hx y hy ↦ ?_
        rw [getLast?_replicate_pos hcK', Option.mem_def, Option.some.injEq] at hx
        rw [ih_hd, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy, nat_dist_le_one_iff]; omega
      refine hch12.append (List.isChain_singleton _) fun x hx y hy ↦ ?_
      rw [List.getLast?_append_of_ne_nil _ hinner_ne, ih_last,
        Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy, nat_dist_le_one_iff]; omega
    · intro x; dsimp [vLoopAux]
      rw [List.count_append, List.count_append, List.count_replicate, ih_cnt x,
        List.count_cons, List.count_nil]
      simp only [beq_iff_eq]; dsimp [c']
      by_cases hx2 : x = m + n + 2
      · subst hx2; split_ifs <;> omega
      · by_cases hx1 : x = m + n + 1
        · subst hx1; have := hmid (m + n + 1) (by omega) (by omega); split_ifs <;> omega
        · split_ifs <;> omega

private lemma exists_vPlateau_list {K m : ℕ} (hK : 1 ≤ K) {M : Multiset ℕ}
    (hcard : M.card = 2 * K) (hmK : m ≤ K) (hmem : ∀ x ∈ M, m ≤ x ∧ x ≤ K)
    (hcK : 1 ≤ M.count K) (hcm : 1 ≤ M.count m)
    (hmid : ∀ t, m < t → t < K → 2 ≤ M.count t) :
    ∃ p : List ℕ,
      (p : Multiset ℕ) = M ∧ p.length = 2 * K ∧ p.head? = some K ∧
      (∀ z ∈ p.getLast?, Nat.dist z K ≤ 1) ∧
      p.IsChain (fun a b ↦ Nat.dist a b ≤ 1) := by
  rcases eq_or_lt_of_le hmK with hm_eq | hlt
  · subst hm_eq
    refine ⟨List.replicate (2 * m) m, ?_, by simp, head?_replicate_pos (by omega) m, ?_,
      isChain_replicate_nat_dist _ _⟩
    · symm; rw [Multiset.coe_replicate, Multiset.eq_replicate]
      exact ⟨hcard, fun x hx ↦ by have := hmem x hx; omega⟩
    · intro z hz; rw [(List.mem_replicate.mp (List.mem_of_getLast? hz)).2]; simp
  · let n := K - m - 1
    have hKn : m + n + 1 = K := by omega
    obtain ⟨hhd, hlast, hch, hcnt⟩ := vLoopAux_spec m n (fun t ↦ M.count t)
      (by rwa [hKn]) hcm (fun t h1 h2 ↦ hmid t h1 (by omega))
    let p := vLoopAux m n (fun t ↦ M.count t)
    have hpM : (p : Multiset ℕ) = M := by
      ext x
      rw [Multiset.coe_count, hcnt x, hKn]
      split_ifs with h
      · rfl
      · symm; exact Multiset.count_eq_zero.mpr fun hxM ↦ h (hmem x hxM)
    have hplen : p.length = 2 * K := by
      have := congrArg Multiset.card hpM
      simpa [hcard] using this
    refine ⟨p, hpM, hplen, ?_, ?_, hch⟩
    · rwa [hKn] at hhd
    · intro z hz
      rw [hlast, Option.mem_def, Option.some.injEq] at hz
      rw [← hz, nat_dist_le_one_iff]; omega

private lemma two_le_count_of_lt {l : List ℕ} {i₁ i₂ : ℕ} (h₁₂ : i₁ < i₂) (h₂ : i₂ < l.length)
    {t : ℕ} (ht₁ : l[i₁]'(h₁₂.trans h₂) = t) (ht₂ : l[i₂]'h₂ = t) :
    2 ≤ l.count t := by
  have hsplit : l = l.take i₂ ++ (l[i₂]'h₂ :: l.drop (i₂ + 1)) := by
    rw [← List.drop_eq_getElem_cons h₂, List.take_append_drop]
  have hmem₁ : t ∈ l.take i₂ := by
    have hlt_take : i₁ < (l.take i₂).length := by simp [Nat.min_eq_left h₂.le, h₁₂]
    have helem : (l.take i₂)[i₁]'hlt_take = t := by simp [ht₁]
    rw [← helem]; exact List.getElem_mem _
  have hc₁ : 1 ≤ (l.take i₂).count t := List.count_pos_iff.mpr hmem₁
  have hc₂ : 1 ≤ (l[i₂]'h₂ :: l.drop (i₂ + 1)).count t := by rw [ht₂, List.count_cons_self]; omega
  have := congrArg (List.count t) hsplit
  rw [List.count_append] at this; omega

private lemma add_mod_right_mod (a b M : ℕ) : (a + b % M) % M = (a + b) % M := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma mod_add_mod_eq (a b M : ℕ) : (a % M + b) % M = (a + b) % M := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private def shiftPerm {M : ℕ} (hM : 0 < M) (s : ℕ) : Equiv.Perm (Fin M) where
  toFun j := ⟨(s + j.val) % M, Nat.mod_lt _ hM⟩
  invFun j := ⟨(M - s % M + j.val) % M, Nat.mod_lt _ hM⟩
  left_inv j := by
    ext; dsimp
    have hs : s % M < M := Nat.mod_lt _ hM
    have hj := j.isLt
    calc
      (M - s % M + (s + j.val) % M) % M
        = (M - s % M + (s + j.val)) % M := add_mod_right_mod _ _ _
      _ = (s + (M - s % M + j.val)) % M := by congr 1; omega
      _ = (s % M + (M - s % M + j.val)) % M := (mod_add_mod_eq _ _ _).symm
      _ = (M + j.val) % M := by congr 1; omega
      _ = j.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext; dsimp
    have hs : s % M < M := Nat.mod_lt _ hM
    have hj := j.isLt
    calc
      (s + (M - s % M + j.val) % M) % M
        = (s + (M - s % M + j.val)) % M := add_mod_right_mod _ _ _
      _ = (s % M + (M - s % M + j.val)) % M := (mod_add_mod_eq _ _ _).symm
      _ = (M + j.val) % M := by congr 1; omega
      _ = j.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]

private lemma isCircularContinuous_comp_shiftPerm {M : ℕ} (hM : 0 < M) {u : Fin M → ℕ}
    (hu : IsCircularContinuous u) (s : ℕ) :
    IsCircularContinuous (u ∘ shiftPerm hM s) := by
  rw [isCircularContinuous_iff] at hu ⊢
  intro i j hij
  refine hu (shiftPerm hM s i) (shiftPerm hM s j) ?_
  dsimp [shiftPerm]
  rw [hij, add_mod_right_mod, ← Nat.add_assoc, ← mod_add_mod_eq]

private lemma exists_perm_of_ofFn_perm {n : ℕ} {v u : Fin n → ℕ}
    (h : (List.ofFn v).Perm (List.ofFn u)) :
    ∃ σ : Equiv.Perm (Fin n), v = u ∘ σ := by
  have hperm : (List.ofFn (v ∘ Tuple.sort v)).Perm (List.ofFn (u ∘ Tuple.sort u)) :=
    ((Tuple.sort v).ofFn_comp_perm v).trans (h.trans ((Tuple.sort u).ofFn_comp_perm u).symm)
  have heq : v ∘ Tuple.sort v = u ∘ Tuple.sort u :=
    List.ofFn_injective <| hperm.eq_of_pairwise'
      (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort u).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort v).symm.trans (Tuple.sort u), ?_⟩
  ext i
  simpa using congr_fun heq ((Tuple.sort v).symm i)

private lemma exists_shifted_excursion {K m₁ : ℕ} (hK : 1 ≤ K) {u : Fin (4 * K) → ℕ}
    (hu_cc : IsCircularContinuous u) (hu_le : ∀ i, u i ≤ K) (hm₁_le : ∀ i, m₁ ≤ u i)
    (hu_win : ∀ i : Fin (4 * K),
      ∃ d < 2 * K, u ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ = K)
    {i_min : Fin (4 * K)} (hi_min : u i_min = m₁) (hm₁_lt : m₁ < K) :
    ∃ (u' : Fin (4 * K) → ℕ) (b₀ L₁ : ℕ) (hbL : b₀ < L₁) (hL : L₁ ≤ 2 * K),
      (List.ofFn u').Perm (List.ofFn u) ∧
      IsCircularContinuous u' ∧ (∀ j, u' j ≤ K) ∧ (∀ j, m₁ ≤ u' j) ∧
      1 ≤ b₀ ∧
      u' ⟨0, by omega⟩ = K ∧ u' ⟨b₀, by omega⟩ = m₁ ∧ u' ⟨L₁, by omega⟩ = K := by
  classical
  have h4K : 0 < 4 * K := by omega
  have hex_back : ∃ b, 1 ≤ b ∧ b < 2 * K ∧
      u ⟨(i_min.val + 4 * K - b) % (4 * K), Nat.mod_lt _ h4K⟩ = K := by
    obtain ⟨d, hd, hud⟩ := hu_win ⟨(i_min.val + 2 * K + 1) % (4 * K), Nat.mod_lt _ h4K⟩
    have hmod : (((i_min.val + 2 * K + 1) % (4 * K)) + d) % (4 * K) =
        (i_min.val + 2 * K + 1 + d) % (4 * K) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    let b := 4 * K - (2 * K + 1 + d)
    have hb_eq : (i_min.val + 4 * K - b) % (4 * K) =
        (i_min.val + 2 * K + 1 + d) % (4 * K) := by
      congr 1; dsimp [b]; omega
    have hb_ne0 : b ≠ 0 := fun hb0 ↦ by
      have hidx : (⟨(((i_min.val + 2 * K + 1) % (4 * K)) + d) % (4 * K),
          Nat.mod_lt _ h4K⟩ : Fin (4 * K)) = i_min := by
        ext; dsimp
        rw [hmod, ← hb_eq, hb0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i_min.isLt]
      rw [hidx] at hud; omega
    refine ⟨b, by omega, by dsimp [b]; omega, ?_⟩
    have hidx : (⟨(i_min.val + 4 * K - b) % (4 * K), Nat.mod_lt _ h4K⟩ : Fin (4 * K)) =
        ⟨(((i_min.val + 2 * K + 1) % (4 * K)) + d) % (4 * K), Nat.mod_lt _ h4K⟩ := by
      ext; dsimp; rw [hb_eq, hmod]
    rw [hidx]; exact hud
  let b₀ := Nat.find hex_back
  have hb₀_spec := Nat.find_spec hex_back
  have hb₀_min : ∀ b < b₀, ¬ (1 ≤ b ∧ b < 2 * K ∧
      u ⟨(i_min.val + 4 * K - b) % (4 * K), Nat.mod_lt _ h4K⟩ = K) :=
    fun b hb ↦ Nat.find_min hex_back hb
  let s := (i_min.val + 4 * K - b₀) % (4 * K)
  let u' : Fin (4 * K) → ℕ := u ∘ shiftPerm h4K s
  have hu'0 : u' ⟨0, by omega⟩ = K := by
    dsimp [u', shiftPerm, s]; simpa [Nat.mod_mod] using hb₀_spec.2.2
  have hu'_b₀ : u' ⟨b₀, by have := hb₀_spec.2.1; omega⟩ = m₁ := by
    rw [← hi_min]; dsimp [u', shiftPerm, s]
    congr 1; ext; dsimp
    have hb₀_lt : b₀ < 2 * K := hb₀_spec.2.1
    calc
      ((i_min.val + 4 * K - b₀) % (4 * K) + b₀) % (4 * K)
        = (i_min.val + 4 * K - b₀ + b₀) % (4 * K) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i_min.val + 4 * K) % (4 * K) := by congr 1; omega
      _ = i_min.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i_min.isLt]
  have hu'_neK : ∀ j : ℕ, (hj : j ≤ b₀) → 1 ≤ j →
      u' ⟨j, by have := hb₀_spec.2.1; omega⟩ ≠ K := by
    intro j hj1 hj2 heq
    have hb₀_lt : b₀ < 2 * K := hb₀_spec.2.1
    rcases eq_or_lt_of_le hj1 with rfl | hjlt
    · omega
    · apply hb₀_min (b₀ - j) (by omega)
      refine ⟨by omega, by omega, ?_⟩
      dsimp [u', shiftPerm, s] at heq
      convert heq using 2; ext; dsimp
      calc
        (i_min.val + 4 * K - (b₀ - j)) % (4 * K)
          = (i_min.val + 4 * K - b₀ + j) % (4 * K) := by congr 1; omega
        _ = ((i_min.val + 4 * K - b₀) % (4 * K) + j) % (4 * K) := by
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hex_fwd : ∃ L, ∃ (hL : L ≤ 2 * K), 1 ≤ L ∧ u' ⟨L, by omega⟩ = K := by
    obtain ⟨d, hd, hud⟩ := hu_win (shiftPerm h4K s ⟨1, by omega⟩)
    refine ⟨1 + d, by omega, by omega, ?_⟩
    dsimp [u', shiftPerm] at hud ⊢
    convert hud using 2; ext; dsimp
    calc
      (s + (1 + d)) % (4 * K)
        = (s + 1 + d) % (4 * K) := by congr 1; omega
      _ = ((s + 1) % (4 * K) + d) % (4 * K) := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let L₁ := Nat.find hex_fwd
  obtain ⟨hL₁_le, hL₁_pos, hu'L₁⟩ := Nat.find_spec hex_fwd
  have hb₀_lt_L₁ : b₀ < L₁ := by
    by_contra hnot
    exact hu'_neK L₁ (by omega) hL₁_pos hu'L₁
  exact ⟨u', b₀, L₁, hb₀_lt_L₁, hL₁_le, (shiftPerm h4K s).ofFn_comp_perm u,
    isCircularContinuous_comp_shiftPerm h4K hu_cc s,
    fun j ↦ hu_le _, fun j ↦ hm₁_le _,
    hb₀_spec.1, hu'0, hu'_b₀, hu'L₁⟩

private def skeletonLoop (m : ℕ) : ℕ → List ℕ
  | 0 => [m + 1, m]
  | n + 1 => (m + n + 2) :: (skeletonLoop m n ++ [m + n + 1])

private lemma length_skeletonLoop (m : ℕ) :
    ∀ n : ℕ, (skeletonLoop m n).length = 2 * (n + 1)
  | 0 => rfl
  | n + 1 => by simp [skeletonLoop, length_skeletonLoop m n]; omega

private lemma count_skeletonLoop (m a : ℕ) :
    ∀ n : ℕ, (skeletonLoop m n).count a =
      if a = m + n + 1 ∨ a = m then 1 else if m < a ∧ a < m + n + 1 then 2 else 0
  | 0 => by
    dsimp [skeletonLoop]
    rw [List.count_cons, List.count_cons, List.count_nil]
    split_ifs <;> simp_all <;> omega
  | n + 1 => by
    dsimp [skeletonLoop]
    rw [List.count_cons, List.count_append, count_skeletonLoop m a n,
      List.count_cons, List.count_nil]
    split_ifs <;> simp_all <;> omega

private lemma exists_skeleton_submultiset {K m₂ : ℕ} (hK : 1 ≤ K) (hm₂_le : m₂ ≤ K)
    {M₂ : Multiset ℕ} (hcK : 1 ≤ M₂.count K) (hcm₂ : 1 ≤ M₂.count m₂)
    (hmid : ∀ t, m₂ < t → t < K → 2 ≤ M₂.count t) :
    ∃ S : Multiset ℕ,
      S ≤ M₂ ∧ S.card ≤ 2 * K ∧ 1 ≤ S.count K ∧ 1 ≤ S.count m₂ ∧
      (∀ t, m₂ < t → t < K → 2 ≤ S.count t) := by
  rcases eq_or_lt_of_le hm₂_le with hm_eq | hlt
  · subst hm_eq
    refine ⟨{m₂}, ?_, by simp; omega, by simp, by simp, fun _ h1 h2 ↦ by omega⟩
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a = m₂
    · subst ha; simpa using hcK
    · simp [ha]
  · let n := K - m₂ - 1
    have hKn : m₂ + n + 1 = K := by omega
    let S : Multiset ℕ := skeletonLoop m₂ n
    have hS_cnt : ∀ a, S.count a =
        if a = K ∨ a = m₂ then 1 else if m₂ < a ∧ a < K then 2 else 0 := by
      intro a; rw [Multiset.coe_count, count_skeletonLoop, hKn]
    refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro a; rw [hS_cnt a]
      split_ifs with h1 h2
      · rcases h1 with rfl | rfl
        · exact hcK
        · exact hcm₂
      · exact hmid a h2.1 h2.2
      · exact Nat.zero_le _
    · rw [Multiset.coe_card, length_skeletonLoop]; omega
    · rw [hS_cnt K]; split_ifs <;> omega
    · rw [hS_cnt m₂]; split_ifs <;> omega
    · intro t h1 h2; rw [hS_cnt t]; split_ifs <;> omega

private lemma exists_antipodal_of_two_lists {K : ℕ} (hK : 1 ≤ K)
    {u u' : Fin (4 * K) → ℕ} (hperm_u' : (List.ofFn u').Perm (List.ofFn u))
    {A B : Multiset ℕ} {pA pB : List ℕ}
    (hpA_M : (pA : Multiset ℕ) = A) (hpB_M : (pB : Multiset ℕ) = B)
    (hAB : A + B = (List.ofFn u' : Multiset ℕ))
    (hpA_len : pA.length = 2 * K) (hpB_len : pB.length = 2 * K)
    (hpA_hd : pA.head? = some K) (hpB_hd : pB.head? = some K)
    (hpA_last : ∀ z ∈ pA.getLast?, Nat.dist z K ≤ 1)
    (hpB_last : ∀ z ∈ pB.getLast?, Nat.dist z K ≤ 1)
    (hpA_ch : pA.IsChain (fun a b ↦ Nat.dist a b ≤ 1))
    (hpB_ch : pB.IsChain (fun a b ↦ Nat.dist a b ≤ 1)) :
    ∃ σ : Equiv.Perm (Fin (4 * K)),
      IsCircularContinuous (u ∘ σ) ∧
      (u ∘ σ) ⟨0, by omega⟩ = K ∧
      (u ∘ σ) ⟨2 * K, by omega⟩ = K := by
  let p := pA ++ pB
  have hp_len : p.length = 4 * K := by dsimp [p]; rw [List.length_append, hpA_len, hpB_len]; omega
  have hp_ch : p.IsChain (fun a b ↦ Nat.dist a b ≤ 1) := by
    refine hpA_ch.append hpB_ch fun x hx y hy ↦ ?_
    rw [hpB_hd, Option.mem_def, Option.some.injEq] at hy
    rw [← hy]; exact hpA_last x hx
  have hpA_0 : pA[0]'(by omega) = K := by
    rcases pA with _ | ⟨x, xs⟩
    · simp at hpA_len; omega
    · simp only [List.head?_cons, Option.some.injEq] at hpA_hd; exact hpA_hd
  have hpB_0 : pB[0]'(by omega) = K := by
    rcases pB with _ | ⟨x, xs⟩
    · simp at hpB_len; omega
    · simp only [List.head?_cons, Option.some.injEq] at hpB_hd; exact hpB_hd
  have hp0 : p[0]'(by omega) = K := by
    dsimp [p]; rw [List.getElem_append_left (by omega)]; exact hpA_0
  have hp2K : p[2 * K]'(by omega) = K := by
    dsimp [p]; rw [List.getElem_append_right (by omega)]; simpa [hpA_len] using hpB_0
  have hp_wrap : Nat.dist (p[4 * K - 1]'(by omega)) (p[0]'(by omega)) ≤ 1 := by
    have hplast : p[4 * K - 1]'(by omega) = pB[2 * K - 1]'(by omega) := by
      dsimp [p]; rw [List.getElem_append_right (by omega)]; congr 1; omega
    have hne : pB ≠ [] := fun h ↦ by simp [h] at hpB_len; omega
    have hgetLastB : pB.getLast? = some (pB[2 * K - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; congr 2; omega
    rw [hp0, hplast]
    exact hpB_last _ hgetLastB
  let v : Fin (4 * K) → ℕ := fun i ↦ p[i.val]'(by rw [hp_len]; exact i.isLt)
  have hofFn_v : List.ofFn v = p := List.ext_getElem (by simp [hp_len]) (fun _ _ _ ↦ by simp [v])
  have hv_perm_u : (List.ofFn v).Perm (List.ofFn u) := by
    have hv_u' : (List.ofFn v).Perm (List.ofFn u') := by
      rw [hofFn_v, ← Multiset.coe_eq_coe]
      change (pA ++ pB : Multiset ℕ) = _
      rw [← Multiset.coe_add, hpA_M, hpB_M, hAB]
    exact hv_u'.trans hperm_u'
  obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn_perm hv_perm_u
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← hσ, isCircularContinuous_iff]
    intro i j hij
    have hi := i.isLt
    by_cases hlast : i.val + 1 = 4 * K
    · have hj0 : j.val = 0 := by rw [hij, hlast, Nat.mod_self]
      have hi_eq : i.val = 4 * K - 1 := by omega
      dsimp [v]; simpa [hi_eq, hj0] using hp_wrap
    · have hj_eq : j.val = i.val + 1 := by rw [hij, Nat.mod_eq_of_lt (by omega)]
      dsimp [v]; simpa [hj_eq] using (List.isChain_iff_getElem.mp hp_ch) i.val (by omega)
  · rw [← hσ]; exact hp0
  · rw [← hσ]; exact hp2K

private lemma path_prefix_multiset_counts {L K m k₀ : ℕ} (hL : 1 ≤ L) (hk₀ : k₀ < L)
    {a : Fin (L + 1) → ℕ} (ha_step : ∀ j : Fin L, Nat.dist (a j.castSucc) (a j.succ) ≤ 1)
    (ha0 : a 0 = K) (haL : a (Fin.last L) = K) (hak₀ : a ⟨k₀, by omega⟩ = m)
    {l : List ℕ} (hlen : l.length = L) (hget : ∀ j (hj : j < l.length), l[j]'hj = a ⟨j, by omega⟩) :
    1 ≤ (l : Multiset ℕ).count K ∧ 1 ≤ (l : Multiset ℕ).count m ∧
      (∀ t, m < t → t < K → 2 ≤ (l : Multiset ℕ).count t) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0lt : 0 < l.length := by omega
    have helem : l[0]'h0lt = K := by rw [hget 0 h0lt]; exact ha0
    have hpos := List.count_pos_iff.mpr (helem ▸ List.getElem_mem h0lt)
    rw [Multiset.coe_count]; omega
  · have hklt : k₀ < l.length := by omega
    have helem : l[k₀]'hklt = m := by rw [hget k₀ hklt]; exact hak₀
    have hpos := List.count_pos_iff.mpr (helem ▸ List.getElem_mem hklt)
    rw [Multiset.coe_count]; omega
  · intro t hmt htK
    have hk_pos : 0 < k₀ := by
      by_contra hk0
      have : a ⟨k₀, by omega⟩ = a 0 := congrArg a (Fin.ext (by dsimp; omega))
      omega
    obtain ⟨j₁, j₂, _, hj₁₀, hj₀₂, hj₂L, haj₁, haj₂⟩ :=
      exists_lt_gt_eq_of_nat_dist_le_one (a := a) ha_step ha0 haL
        (i₀ := ⟨k₀, by omega⟩) hk_pos hk₀ hak₀ hmt htK
    have h12 : j₁.val < j₂.val := (Fin.lt_def.mp hj₁₀).trans (Fin.lt_def.mp hj₀₂)
    have h2len : j₂.val < l.length := by omega
    rw [Multiset.coe_count]
    exact two_le_count_of_lt h12 h2len
      (by rw [hget j₁.val (h12.trans h2len)]; exact haj₁)
      (by rw [hget j₂.val h2len]; exact haj₂)

/-- For `1 ≤ K`, every circular-continuous sequence `u : Fin (4 * K) → ℕ` bounded by `K` that
attains `K` in every cyclic window of length `2 * K` admits a permutation `σ` such that `u ∘ σ`
remains circular continuous and equals `K` at the antipodal indices `0` and `2 * K`. -/
theorem exists_perm_isCircularContinuous_antipodal {K : ℕ} (hK : 1 ≤ K)
    {u : Fin (4 * K) → ℕ} (hu_cc : IsCircularContinuous u) (hu_le : ∀ i, u i ≤ K)
    (hu_win : ∀ i : Fin (4 * K),
      ∃ d < 2 * K, u ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ = K) :
    ∃ σ : Equiv.Perm (Fin (4 * K)),
      IsCircularContinuous (u ∘ σ) ∧
      (u ∘ σ) ⟨0, by omega⟩ = K ∧
      (u ∘ σ) ⟨2 * K, by omega⟩ = K := by
  classical
  have h4K : 0 < 4 * K := by omega
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ u ⟨⟨0, h4K⟩, Finset.mem_univ _⟩
  let m₁ := u i_min
  have hm₁_le_u : ∀ i, m₁ ≤ u i := fun i ↦ hi_min i (Finset.mem_univ i)
  rcases eq_or_lt_of_le (hu_le i_min) with hm₁K | hm₁_lt_K
  · refine ⟨Equiv.refl _, hu_cc, ?_, ?_⟩
    · change u ⟨0, by omega⟩ = K
      have h1 := hm₁_le_u ⟨0, by omega⟩
      have h2 := hu_le ⟨0, by omega⟩
      dsimp [m₁] at h1; omega
    · change u ⟨2 * K, by omega⟩ = K
      have h1 := hm₁_le_u ⟨2 * K, by omega⟩
      have h2 := hu_le ⟨2 * K, by omega⟩
      dsimp [m₁] at h1; omega
  · obtain ⟨u', b₀, L₁, hb₀_lt_L₁, hL₁_le, hperm_u', hu'_cc, hu'_le, hm₁_le_u',
        hb₀_pos, hu'0, hu'_b₀, hu'L₁⟩ :=
      exists_shifted_excursion hK hu_cc hu_le hm₁_le_u hu_win rfl hm₁_lt_K
    let lu := List.ofFn u'
    have hlu_len : lu.length = 4 * K := List.length_ofFn
    let l₁ := lu.take L₁
    let l₂ := lu.drop L₁
    have hl₁_len : l₁.length = L₁ := by simp [l₁, hlu_len, Nat.min_eq_left (by omega : L₁ ≤ 4 * K)]
    have hl₂_len : l₂.length = 4 * K - L₁ := by simp [l₂, hlu_len]
    let M₁ : Multiset ℕ := l₁
    let M₂ : Multiset ℕ := l₂
    have hM_sum : M₁ + M₂ = (lu : Multiset ℕ) := by
      change (l₁ : Multiset ℕ) + (l₂ : Multiset ℕ) = (lu : Multiset ℕ)
      rw [Multiset.coe_add]
      exact congrArg _ (List.take_append_drop L₁ lu)
    let a₁ : Fin (L₁ + 1) → ℕ := fun j ↦ u' ⟨j.val, by omega⟩
    have ha₁_step : ∀ j : Fin L₁, Nat.dist (a₁ j.castSucc) (a₁ j.succ) ≤ 1 := fun j ↦
      (isCircularContinuous_iff.mp hu'_cc) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
        (Nat.mod_eq_of_lt (by omega)).symm
    obtain ⟨hM₁_cK, hM₁_cm₁, hM₁_mid⟩ :=
      path_prefix_multiset_counts (by omega) hb₀_lt_L₁ ha₁_step hu'0 hu'L₁ hu'_b₀ hl₁_len
        (fun j hj ↦ by simp [l₁, lu, a₁])
    have hM₁_mem : ∀ x ∈ M₁, m₁ ≤ x ∧ x ≤ K := by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take (by simpa [M₁, l₁] using hx))
      exact ⟨hm₁_le_u' j, hu'_le j⟩
    let L₂ := 4 * K - L₁
    let a₂ : Fin (L₂ + 1) → ℕ := fun j ↦ u' ⟨(L₁ + j.val) % (4 * K), Nat.mod_lt _ h4K⟩
    have ha₂_step : ∀ j : Fin L₂, Nat.dist (a₂ j.castSucc) (a₂ j.succ) ≤ 1 := by
      intro j
      refine (isCircularContinuous_iff.mp hu'_cc)
        ⟨(L₁ + j.val) % (4 * K), Nat.mod_lt _ h4K⟩
        ⟨(L₁ + (j.val + 1)) % (4 * K), Nat.mod_lt _ h4K⟩ ?_
      dsimp; rw [mod_add_mod_eq, Nat.add_assoc]
    have ha₂_0 : a₂ 0 = K := by
      dsimp [a₂]; simpa [Nat.mod_eq_of_lt (by omega : L₁ < 4 * K)] using hu'L₁
    have ha₂_last : a₂ (Fin.last L₂) = K := by
      dsimp [a₂]; simpa [show L₁ + L₂ = 4 * K by dsimp [L₂]; omega] using hu'0
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin L₂ ↦ u' ⟨L₁ + k.val, by omega⟩) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let m₂ := u' ⟨L₁ + k_min.val, by omega⟩
    have hm₂_mem_M₂ : ∀ x ∈ M₂, m₂ ≤ x ∧ x ≤ K := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (by simpa [M₂] using hx : x ∈ l₂)
      have hget : l₂[idx] = u' ⟨L₁ + idx, by omega⟩ := by simp [l₂, lu]
      rw [hget]
      exact ⟨hk_min ⟨idx, by omega⟩ (Finset.mem_univ _), hu'_le _⟩
    have hak_min : a₂ ⟨k_min.val, by omega⟩ = m₂ := by
      dsimp [a₂, m₂]; congr 1; ext; exact Nat.mod_eq_of_lt (by have := k_min.isLt; omega)
    obtain ⟨hM₂_cK, hM₂_cm₂, hM₂_mid⟩ :=
      path_prefix_multiset_counts (by dsimp [L₂]; omega) k_min.isLt ha₂_step ha₂_0 ha₂_last
        hak_min hl₂_len (fun j hj ↦ by
          dsimp [l₂, lu, a₂]; rw [List.getElem_drop, List.getElem_ofFn]
          congr 1; ext; exact (Nat.mod_eq_of_lt (by omega)).symm)
    obtain ⟨S, hS_le, hS_card, hS_cK, hS_cm₂, hS_mid⟩ :=
      exists_skeleton_submultiset (M₂ := M₂) hK (hu'_le _) hM₂_cK hM₂_cm₂ hM₂_mid
    obtain ⟨R_extra, hM₂_decomp⟩ := Multiset.le_iff_exists_add.mp hS_le
    obtain ⟨rList, hrList⟩ := Quot.exists_rep R_extra
    have hr_eq : (rList : Multiset ℕ) = R_extra := hrList
    have hr_len : 2 * K - L₁ ≤ rList.length := by
      have hc := congrArg Multiset.card hM₂_decomp
      rw [Multiset.card_add, ← hr_eq, Multiset.coe_card] at hc
      have hc' : l₂.length = S.card + rList.length := hc
      omega
    let D : Multiset ℕ := rList.take (2 * K - L₁)
    let D' : Multiset ℕ := rList.drop (2 * K - L₁)
    have hDD' : D + D' = R_extra := by
      change (rList.take (2 * K - L₁) : Multiset ℕ) + (rList.drop (2 * K - L₁) : Multiset ℕ) =
        R_extra
      rw [Multiset.coe_add, List.take_append_drop, hr_eq]
    have hD_card : D.card = 2 * K - L₁ := by
      change (rList.take (2 * K - L₁)).length = 2 * K - L₁
      rw [List.length_take, Nat.min_eq_left hr_len]
    let A := M₁ + D
    let B := S + D'
    have hAB : A + B = (lu : Multiset ℕ) := by
      calc
        A + B = M₁ + (S + (D + D')) := by dsimp [A, B]; ac_rfl
        _ = M₁ + M₂ := by rw [hDD', ← hM₂_decomp]
        _ = (lu : Multiset ℕ) := hM_sum
    have hA_card : A.card = 2 * K := by
      rw [Multiset.card_add, show M₁.card = L₁ from hl₁_len, hD_card]; omega
    have hB_card : B.card = 2 * K := by
      have := congrArg Multiset.card hAB
      rw [Multiset.card_add, hA_card, Multiset.coe_card, hlu_len] at this; omega
    have hR_mem : ∀ x ∈ R_extra, m₂ ≤ x ∧ x ≤ K := fun x hx ↦
      hm₂_mem_M₂ x (by rw [hM₂_decomp, Multiset.mem_add]; exact Or.inr hx)
    have hA_mem : ∀ x ∈ A, m₁ ≤ x ∧ x ≤ K := by
      intro x hx; rw [Multiset.mem_add] at hx
      rcases hx with hx | hx
      · exact hM₁_mem x hx
      · have h := hR_mem x (by rw [← hDD', Multiset.mem_add]; exact Or.inl hx)
        exact ⟨(hm₁_le_u' _).trans h.1, h.2⟩
    have hB_mem : ∀ x ∈ B, m₂ ≤ x ∧ x ≤ K := by
      intro x hx; rw [Multiset.mem_add] at hx
      rcases hx with hx | hx
      · exact hm₂_mem_M₂ x (Multiset.mem_of_le hS_le hx)
      · exact hR_mem x (by rw [← hDD', Multiset.mem_add]; exact Or.inr hx)
    obtain ⟨pA, hpA_M, hpA_len, hpA_hd, hpA_last, hpA_ch⟩ :=
      exists_vPlateau_list hK hA_card hm₁_lt_K.le hA_mem
        (le_trans hM₁_cK
          (by rw [show A = M₁ + D from rfl, Multiset.count_add]; exact Nat.le_add_right _ _))
        (le_trans hM₁_cm₁
          (by rw [show A = M₁ + D from rfl, Multiset.count_add]; exact Nat.le_add_right _ _))
        (fun t h1 h2 ↦ le_trans (hM₁_mid t h1 h2)
          (by rw [show A = M₁ + D from rfl, Multiset.count_add]; exact Nat.le_add_right _ _))
    obtain ⟨pB, hpB_M, hpB_len, hpB_hd, hpB_last, hpB_ch⟩ :=
      exists_vPlateau_list hK hB_card (hu'_le _) hB_mem
        (le_trans hS_cK
          (by rw [show B = S + D' from rfl, Multiset.count_add]; exact Nat.le_add_right _ _))
        (le_trans hS_cm₂
          (by rw [show B = S + D' from rfl, Multiset.count_add]; exact Nat.le_add_right _ _))
        (fun t h1 h2 ↦ le_trans (hS_mid t h1 h2)
          (by rw [show B = S + D' from rfl, Multiset.count_add]; exact Nat.le_add_right _ _))
    exact exists_antipodal_of_two_lists hK hperm_u' hpA_M hpB_M hAB hpA_len hpB_len
      hpA_hd hpB_hd hpA_last hpB_last hpA_ch hpB_ch

/-! ### Part 4: Single-arc and full-circle V-rearrangement inequality -/

private lemma sum_arc_ge_model {K : ℕ} (hK : 1 ≤ K) {w : ℕ → ℕ}
    (hw : ∀ m ≤ K, w 0 + 2 * (∑ t ∈ Finset.Icc 1 m, w t) ≤ (2 * m + 1) * w m)
    {a : Fin (2 * K + 1) → ℕ}
    (ha_step : ∀ j : Fin (2 * K), Nat.dist (a j.castSucc) (a j.succ) ≤ 1)
    (ha0 : a 0 = K) (haL : a (Fin.last (2 * K)) = K) (ha_le : ∀ j, a j ≤ K) :
    w K + 2 * (∑ t ∈ Finset.Ico 1 K, w t) + w 0 ≤
      ∑ j : Fin (2 * K), w (a j.castSucc) := by
  classical
  let f : ℕ → ℕ := fun j ↦ w (a ⟨j % (2 * K + 1), Nat.mod_lt _ (by omega)⟩)
  have hf_eq : ∀ j : Fin (2 * K), w (a j.castSucc) = f j.val := by
    intro j
    dsimp [f]
    congr 2; ext; dsimp
    exact (Nat.mod_eq_of_lt (by have := j.isLt; omega)).symm
  simp_rw [hf_eq]
  rw [Fin.sum_univ_eq_sum_range f, Finset.range_eq_Ico]
  have h1_mem : 1 ∈ Finset.Ico 1 (2 * K) := by rw [Finset.mem_Ico]; omega
  obtain ⟨j_min, hj_min_mem, hj_min⟩ :=
    Finset.exists_min_image (Finset.Ico 1 (2 * K)) f ⟨1, h1_mem⟩
  have hj_min_bounds : 1 ≤ j_min ∧ j_min < 2 * K := Finset.mem_Ico.mp hj_min_mem
  let i₀ : Fin (2 * K + 1) := ⟨j_min, by omega⟩
  have hfj_min : f j_min = w (a i₀) := by
    dsimp [f, i₀]; congr 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  have hm_le : a i₀ ≤ K := ha_le i₀
  have hsplit0 : (∑ j ∈ Finset.Ico 0 (2 * K), f j) =
      w K + ∑ j ∈ Finset.Ico 1 (2 * K), f j := by
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ 2 * K),
      Nat.Ico_succ_singleton 0, Finset.sum_singleton]
    congr 1
    exact congrArg w ha0
  rw [hsplit0]
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · have hge_int : (2 * K - 1) * w K ≤ ∑ j ∈ Finset.Ico 1 (2 * K), f j := by
      calc
        (2 * K - 1) * w K
          = ∑ _j ∈ Finset.Ico 1 (2 * K), f j_min := by rw [hfj_min, hm_eq]; simp [Nat.card_Ico]
        _ ≤ ∑ j ∈ Finset.Ico 1 (2 * K), f j := Finset.sum_le_sum fun j hj ↦ hj_min j hj
    have hwK := hw K le_rfl
    have hIcc : (∑ t ∈ Finset.Icc 1 K, w t) = (∑ t ∈ Finset.Ico 1 K, w t) + w K := by
      rw [← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.sum_Ico_consecutive _ hK (by omega : K ≤ K + 1),
        Nat.Ico_succ_singleton K, Finset.sum_singleton]
    rw [hIcc] at hwK
    have hmul : (2 * K + 1) * w K = (2 * K - 1) * w K + 2 * w K := by
      rw [show 2 * K + 1 = (2 * K - 1) + 2 by omega, Nat.add_mul]
    omega
  · have hex_pair : ∀ t : ℕ, ∃ j₁ j₂ : ℕ,
        a i₀ < t ∧ t < K →
          1 ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < 2 * K ∧
          a ⟨j₁ % (2 * K + 1), Nat.mod_lt _ (by omega)⟩ = t ∧
          a ⟨j₂ % (2 * K + 1), Nat.mod_lt _ (by omega)⟩ = t := by
      intro t
      by_cases ht : a i₀ < t ∧ t < K
      · obtain ⟨idx₁, idx₂, hpos₁, h10, h02, hlt₂, ha₁, ha₂⟩ :=
          exists_lt_gt_eq_of_nat_dist_le_one ha_step ha0 haL
            (i₀ := i₀) (by dsimp [i₀]; omega) (by dsimp [i₀]; omega) rfl ht.1 ht.2
        refine ⟨idx₁.val, idx₂.val, fun _ ↦ ⟨hpos₁,
          (Fin.lt_def.mp h10).trans (Fin.lt_def.mp h02), hlt₂, ?_, ?_⟩⟩
        · convert ha₁ using 2; ext; dsimp; exact Nat.mod_eq_of_lt idx₁.isLt
        · convert ha₂ using 2; ext; dsimp; exact Nat.mod_eq_of_lt idx₂.isLt
      · exact ⟨0, 0, fun h ↦ absurd h ht⟩
    let idxL : ℕ → ℕ := fun t ↦ Classical.choose (hex_pair t)
    let idxR : ℕ → ℕ := fun t ↦ Classical.choose (Classical.choose_spec (hex_pair t))
    have hidx_spec : ∀ t, a i₀ < t ∧ t < K →
        1 ≤ idxL t ∧ idxL t < idxR t ∧ idxR t < 2 * K ∧
        a ⟨idxL t % (2 * K + 1), Nat.mod_lt _ (by omega)⟩ = t ∧
        a ⟨idxR t % (2 * K + 1), Nat.mod_lt _ (by omega)⟩ = t :=
      fun t ↦ Classical.choose_spec (Classical.choose_spec (hex_pair t))
    let pairSet : ℕ → Finset ℕ := fun t ↦ {idxL t, idxR t}
    have hpair_sub : ∀ t ∈ Finset.Ioo (a i₀) K, pairSet t ⊆ Finset.Ico 1 (2 * K) := by
      intro t ht
      have hj := hidx_spec t (Finset.mem_Ioo.mp ht)
      intro j hmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [Finset.mem_Ico]
      rcases hmem with rfl | rfl <;> omega
    have hpair_spec : ∀ t ∈ Finset.Ioo (a i₀) K,
        (pairSet t).card = 2 ∧
        (∀ j ∈ pairSet t, a ⟨j % (2 * K + 1), Nat.mod_lt _ (by omega)⟩ = t) ∧
        (∑ j ∈ pairSet t, f j) = 2 * w t := by
      intro t ht
      have hj := hidx_spec t (Finset.mem_Ioo.mp ht)
      refine ⟨Finset.card_pair (by omega), ?_, ?_⟩
      · intro j hmem
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hj.2.2.2.1
        · exact hj.2.2.2.2
      · dsimp [pairSet, f]
        rw [Finset.sum_pair (by omega), hj.2.2.2.1, hj.2.2.2.2]
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.Ioo (a i₀) K : Set ℕ) pairSet := by
      intro t₁ ht₁ t₂ ht₂ hne
      change Disjoint (pairSet t₁) (pairSet t₂)
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne (((hpair_spec t₁ ht₁).2.1 j hj₁).symm.trans ((hpair_spec t₂ ht₂).2.1 j hj₂))
    let P := (Finset.Ioo (a i₀) K).biUnion pairSet
    have hP_sub : P ⊆ Finset.Ico 1 (2 * K) :=
      Finset.biUnion_subset.mpr fun t ht ↦ hpair_sub t ht
    have hP_card : P.card = 2 * (K - (a i₀ + 1)) := by
      rw [Finset.card_biUnion hdisj]
      have hsum2 : (∑ t ∈ Finset.Ioo (a i₀) K, (pairSet t).card) =
          ∑ _t ∈ Finset.Ioo (a i₀) K, 2 :=
        Finset.sum_congr rfl fun t ht ↦ (hpair_spec t ht).1
      rw [hsum2, Finset.sum_const, Nat.card_Ioo, Nat.nsmul_eq_mul]; omega
    have hP_sum : (∑ j ∈ P, f j) = 2 * ∑ t ∈ Finset.Ioo (a i₀) K, w t := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t ht ↦ (hpair_spec t ht).2.2
    let Q := Finset.Ico 1 (2 * K) \ P
    have hPQ_sum : (∑ j ∈ Q, f j) + (∑ j ∈ P, f j) = ∑ j ∈ Finset.Ico 1 (2 * K), f j :=
      Finset.sum_sdiff hP_sub
    have hQ_card : Q.card = 2 * a i₀ + 1 := by
      have hcards : Q.card + P.card = (Finset.Ico 1 (2 * K)).card :=
        Finset.card_sdiff_add_card_eq_card hP_sub
      rw [hP_card, Nat.card_Ico] at hcards
      omega
    have hQ_sum : (2 * a i₀ + 1) * w (a i₀) ≤ ∑ j ∈ Q, f j := by
      calc
        (2 * a i₀ + 1) * w (a i₀)
          = ∑ _j ∈ Q, f j_min := by rw [hfj_min]; simp [hQ_card]
        _ ≤ ∑ j ∈ Q, f j := Finset.sum_le_sum fun j hj ↦ hj_min j (Finset.sdiff_subset hj)
    have hw_m := hw (a i₀) hm_lt.le
    have hIco_split : (∑ t ∈ Finset.Icc 1 (a i₀), w t) + (∑ t ∈ Finset.Ioo (a i₀) K, w t) =
        ∑ t ∈ Finset.Ico 1 K, w t := by
      rcases eq_or_lt_of_le (Nat.zero_le (a i₀)) with hm0 | hm_pos
      · rw [← hm0]
        have hempty : Finset.Icc 1 0 = ∅ := by simp
        rw [hempty, Finset.sum_empty, zero_add]; rfl
      · rw [← Finset.Ico_add_one_right_eq_Icc]
        exact Finset.sum_Ico_consecutive w (by omega : 1 ≤ a i₀ + 1) (by omega : a i₀ + 1 ≤ K)
    omega

/-- Full-circle V-rearrangement inequality: for `1 ≤ K`, any weight function `w : ℕ → ℕ`
satisfying `w 0 + 2 * ∑_{t=1}^m w t ≤ (2 * m + 1) * w m` for all `m ≤ K`, and any
circular-continuous sequence `u : Fin (4 * K) → ℕ` bounded by `K` that attains `K` in every cyclic
window of length `2 * K`, the Gray-code model sequence minimizes the total weight sum. -/
theorem sum_circularContinuous_ge_grayTypeModel {K : ℕ} (hK : 1 ≤ K) {w : ℕ → ℕ}
    (hw : ∀ m ≤ K, w 0 + 2 * (∑ t ∈ Finset.Icc 1 m, w t) ≤ (2 * m + 1) * w m)
    {u : Fin (4 * K) → ℕ} (hu_cc : IsCircularContinuous u) (hu_le : ∀ i, u i ≤ K)
    (hu_win : ∀ i : Fin (4 * K),
      ∃ d < 2 * K, u ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ = K) :
    (∑ i : Fin (4 * K), w (grayTypeModel K i)) ≤ ∑ i : Fin (4 * K), w (u i) := by
  obtain ⟨σ, hcc, h0, h2K⟩ :=
    exists_perm_isCircularContinuous_antipodal hK hu_cc hu_le hu_win
  let v := u ∘ σ
  have hv0 : v ⟨0, by omega⟩ = K := h0
  have hv2K : v ⟨2 * K, by omega⟩ = K := h2K
  have hv_le : ∀ i, v i ≤ K := fun i ↦ hu_le (σ i)
  have hsum_eq : (∑ i : Fin (4 * K), w (v i)) = ∑ i : Fin (4 * K), w (u i) :=
    Equiv.Perm.sum_comp σ Finset.univ (fun i ↦ w (u i)) (by simp)
  rw [← hsum_eq, sum_weight_grayTypeModel hK w]
  let a₁ : Fin (2 * K + 1) → ℕ := fun j ↦ v ⟨j.val, by omega⟩
  have ha₁_step : ∀ j : Fin (2 * K), Nat.dist (a₁ j.castSucc) (a₁ j.succ) ≤ 1 := fun j ↦
    (isCircularContinuous_iff.mp hcc) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
      (Nat.mod_eq_of_lt (by omega)).symm
  have harc₁ := sum_arc_ge_model hK hw ha₁_step hv0 hv2K (fun _ ↦ hv_le _)
  let a₂ : Fin (2 * K + 1) → ℕ := fun j ↦
    v ⟨(2 * K + j.val) % (4 * K), Nat.mod_lt _ (by omega)⟩
  have ha₂_step : ∀ j : Fin (2 * K), Nat.dist (a₂ j.castSucc) (a₂ j.succ) ≤ 1 := by
    intro j
    refine (isCircularContinuous_iff.mp hcc)
      ⟨(2 * K + j.val) % (4 * K), Nat.mod_lt _ (by omega)⟩
      ⟨(2 * K + (j.val + 1)) % (4 * K), Nat.mod_lt _ (by omega)⟩ ?_
    dsimp
    rw [mod_add_mod_eq, Nat.add_assoc]
  have ha₂_0 : a₂ 0 = K := by
    dsimp [a₂]; simpa [Nat.mod_eq_of_lt (by omega : 2 * K < 4 * K)] using hv2K
  have ha₂_last : a₂ (Fin.last (2 * K)) = K := by
    dsimp [a₂]; simpa [show 2 * K + 2 * K = 4 * K by omega] using hv0
  have harc₂ := sum_arc_ge_model hK hw ha₂_step ha₂_0 ha₂_last (fun _ ↦ hv_le _)
  have hv_split : (∑ i : Fin (4 * K), w (v i)) =
      (∑ j : Fin (2 * K), w (a₁ j.castSucc)) +
      (∑ j : Fin (2 * K), w (a₂ j.castSucc)) := by
    rw [sum_fin_four_mul (fun i ↦ w (v i))]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [a₂]
    congr 2; ext; dsimp
    exact (Nat.mod_eq_of_lt (by have := j.isLt; omega)).symm
  omega

/-- Joint-hypothesis non-vacuity witness for `sum_circularContinuous_ge_grayTypeModel` at `K = 2`,
exhibiting a non-constant weight function `w : ℕ → ℕ` and a circular-continuous sequence
`u : Fin (4 * 2) → ℕ` distinct from `grayTypeModel 2` that satisfy all hypotheses and yield a
strict weight inequality. -/
theorem nonvacuity_circularContinuous_two :
    let w : ℕ → ℕ := fun t ↦ 4 + t
    let u : Fin (4 * 2) → ℕ := ![2, 1, 1, 1, 2, 1, 0, 1]
    1 ≤ 2 ∧
      (∀ m ≤ 2, w 0 + 2 * (∑ t ∈ Finset.Icc 1 m, w t) ≤ (2 * m + 1) * w m) ∧
      IsCircularContinuous u ∧
      (∀ i, u i ≤ 2) ∧
      (∀ i : Fin (4 * 2), ∃ d < 2 * 2, u ⟨(i.val + d) % (4 * 2), Nat.mod_lt _ (by omega)⟩ = 2) ∧
      u ≠ grayTypeModel 2 ∧
      (∑ i : Fin (4 * 2), w (grayTypeModel 2 i)) < ∑ i : Fin (4 * 2), w (u i) := by
  intro w u
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [isCircularContinuous_iff]
    decide
  · decide
  · decide
  · intro h
    have h2 := congrArg (fun f ↦ f ⟨2, by decide⟩) h
    simp [u, grayTypeModel_def] at h2
  · decide

end Papers.arxiv_2108_08177
