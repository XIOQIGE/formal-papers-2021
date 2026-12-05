module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.SplitGlue

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 1.1 and Corollary 1.1: Monotonic Triangulation Theorems

Formalization of Theorem 1.1 (`\label{tmonotone}`, `main.tex:224-322`) and Corollary 1.1
(`\label{cYAO}`, `main.tex:329-349`) of `arXiv:2104.01777` (Le–Gusfield).

## Main definitions

- `IsMinVert`, `IsSecondMinVert`, `IsThirdMinVert`, `IsFourthMinVert`: characterizations of the
  four smallest-weight vertices `v₁, v₂, v₃, v₄` of a weighted convex polygon `P(n, w)`.

## Main results

- `theorem_1_1`: for any strictly monotonic triangle-weight function `f`
  on `Set.range w` and any convex `n`-gon (`n ≥ 3`) with distinct vertex weights `w`, in every
  optimal triangulation `T`, the minimum-weight vertex `v₁` is connected (`T.isEdge`) to both
  `v₂` and `v₃`.
- `theorem_1_1_rankVert`, `theorem_1_1_multiplicative`, `theorem_1_1_additive`: direct
  specializations via `rankVert`, for multiplicative weights on positive reals, and for additive
  weights.
- `corollary_1_1`: for `n ≥ 4`, distinct weights `w`, and strictly monotonic `f`,
  if `v₂` and `v₃` are the two boundary neighbors of `v₁`, then every optimal triangulation
  contains either the internal diagonal `s(v₂, v₃)` or the internal diagonal `s(v₁, v₄)`.
- `corollary_1_1_rankVert`, `corollary_1_1_multiplicative`, `corollary_1_1_additive`: direct
  specializations of Corollary 1.1.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: Smallest-Weight Vertices and Order Statistics -/

/-- `v₁` is the unique minimum-weight vertex of `(n, w)`. -/
def IsMinVert {n : ℕ} (w : Fin n → ℝ) (v₁ : Fin n) : Prop :=
  ∀ x : Fin n, x ≠ v₁ → w v₁ < w x

/-- `v₂` is the second smallest-weight vertex of `(n, w)` (after `v₁`). -/
def IsSecondMinVert {n : ℕ} (w : Fin n → ℝ) (v₁ v₂ : Fin n) : Prop :=
  v₂ ≠ v₁ ∧ ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → w v₂ < w x

/-- `v₃` is the third smallest-weight vertex of `(n, w)` (after `v₁, v₂`). -/
def IsThirdMinVert {n : ℕ} (w : Fin n → ℝ) (v₁ v₂ v₃ : Fin n) : Prop :=
  v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → w v₃ < w x

/-- `v₄` is the fourth smallest-weight vertex of `(n, w)` (after `v₁, v₂, v₃`). -/
def IsFourthMinVert {n : ℕ} (w : Fin n → ℝ) (v₁ v₂ v₃ v₄ : Fin n) : Prop :=
  v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃ ∧
    ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → x ≠ v₄ → w v₄ < w x

theorem isMinVert_iff {n : ℕ} {w : Fin n → ℝ} {v₁ : Fin n} :
    IsMinVert w v₁ ↔ ∀ x : Fin n, x ≠ v₁ → w v₁ < w x :=
  Iff.rfl

theorem isSecondMinVert_iff {n : ℕ} {w : Fin n → ℝ} {v₁ v₂ : Fin n} :
    IsSecondMinVert w v₁ v₂ ↔ v₂ ≠ v₁ ∧ ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → w v₂ < w x :=
  Iff.rfl

theorem isThirdMinVert_iff {n : ℕ} {w : Fin n → ℝ} {v₁ v₂ v₃ : Fin n} :
    IsThirdMinVert w v₁ v₂ v₃ ↔
      v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → w v₃ < w x :=
  Iff.rfl

theorem isFourthMinVert_iff {n : ℕ} {w : Fin n → ℝ} {v₁ v₂ v₃ v₄ : Fin n} :
    IsFourthMinVert w v₁ v₂ v₃ v₄ ↔
      v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃ ∧
        ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → x ≠ v₄ → w v₄ < w x :=
  Iff.rfl

theorem rankVert_isMinVert {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ} (hw : Function.Injective w) :
    IsMinVert w (rankVert w ⟨0, by omega⟩) := by
  intro x hx
  have hlt : (⟨0, by omega⟩ : Fin n) < (rankVert w).symm x := by
    have hne : (⟨0, by omega⟩ : Fin n) ≠ (rankVert w).symm x := fun h ↦
      hx (by rw [← (rankVert w).apply_symm_apply x, ← h])
    exact lt_of_le_of_ne (Nat.zero_le _) hne
  simpa using rankVert_strictMono hw hlt

theorem rankVert_isSecondMinVert {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) :
    IsSecondMinVert w (rankVert w ⟨0, by omega⟩) (rankVert w ⟨1, by omega⟩) := by
  refine ⟨(rankVert w).injective.ne (by simp [Fin.ext_iff]), ?_⟩
  intro x hx1 hx2
  have h0 : (rankVert w).symm x ≠ ⟨0, by omega⟩ := fun h ↦
    hx1 (by rw [← (rankVert w).apply_symm_apply x, h])
  have h1 : (rankVert w).symm x ≠ ⟨1, by omega⟩ := fun h ↦
    hx2 (by rw [← (rankVert w).apply_symm_apply x, h])
  have hlt : (⟨1, by omega⟩ : Fin n) < (rankVert w).symm x := by
    change 1 < ((rankVert w).symm x).val
    have h0' : ((rankVert w).symm x).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have h1' : ((rankVert w).symm x).val ≠ 1 := fun h ↦ h1 (Fin.ext h)
    omega
  simpa using rankVert_strictMono hw hlt

theorem rankVert_isThirdMinVert {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) :
    IsThirdMinVert w (rankVert w ⟨0, by omega⟩) (rankVert w ⟨1, by omega⟩)
      (rankVert w ⟨2, by omega⟩) := by
  refine ⟨(rankVert w).injective.ne (by simp [Fin.ext_iff]),
    (rankVert w).injective.ne (by simp [Fin.ext_iff]), ?_⟩
  intro x hx1 hx2 hx3
  have h0 : ((rankVert w).symm x).val ≠ 0 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨0, by omega⟩ := Fin.ext h
    exact hx1 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have h1 : ((rankVert w).symm x).val ≠ 1 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨1, by omega⟩ := Fin.ext h
    exact hx2 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have h2 : ((rankVert w).symm x).val ≠ 2 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨2, by omega⟩ := Fin.ext h
    exact hx3 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have hlt : (⟨2, by omega⟩ : Fin n) < (rankVert w).symm x := by
    change 2 < ((rankVert w).symm x).val; omega
  simpa using rankVert_strictMono hw hlt

theorem rankVert_isFourthMinVert {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) :
    IsFourthMinVert w (rankVert w ⟨0, by omega⟩) (rankVert w ⟨1, by omega⟩)
      (rankVert w ⟨2, by omega⟩) (rankVert w ⟨3, by omega⟩) := by
  refine ⟨(rankVert w).injective.ne (by simp [Fin.ext_iff]),
    (rankVert w).injective.ne (by simp [Fin.ext_iff]),
    (rankVert w).injective.ne (by simp [Fin.ext_iff]), ?_⟩
  intro x hx1 hx2 hx3 hx4
  have h0 : ((rankVert w).symm x).val ≠ 0 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨0, by omega⟩ := Fin.ext h
    exact hx1 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have h1 : ((rankVert w).symm x).val ≠ 1 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨1, by omega⟩ := Fin.ext h
    exact hx2 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have h2 : ((rankVert w).symm x).val ≠ 2 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨2, by omega⟩ := Fin.ext h
    exact hx3 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have h3 : ((rankVert w).symm x).val ≠ 3 := fun h ↦ by
    have heq : (rankVert w).symm x = ⟨3, by omega⟩ := Fin.ext h
    exact hx4 (by rw [← (rankVert w).apply_symm_apply x, heq])
  have hlt : (⟨3, by omega⟩ : Fin n) < (rankVert w).symm x := by
    change 3 < ((rankVert w).symm x).val; omega
  simpa using rankVert_strictMono hw hlt

/-- Every injective weight function on `Fin n` (`4 ≤ n`) has a unique fourth-smallest vertex. -/
private theorem exists_fourthMin {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ : Fin n} :
    ∃ v₄ : Fin n, IsFourthMinVert w v₁ v₂ v₃ v₄ := by
  let S : Finset (Fin n) := Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂ ∧ x ≠ v₃)
  have hSne : S.Nonempty := by
    have hsub : Finset.univ \ ({v₁, v₂, v₃} : Finset (Fin n)) ⊆ S := by
      intro x hx
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or, Finset.mem_filter] at hx ⊢
      exact hx
    have hcard : 0 < (Finset.univ \ ({v₁, v₂, v₃} : Finset (Fin n))).card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {v₁, v₂, v₃}
      have h2 : ({v₁, v₂, v₃} : Finset (Fin n)).card ≤ 3 := by
        calc ({v₁, v₂, v₃} : Finset (Fin n)).card
            ≤ ({v₂, v₃} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({v₃} : Finset (Fin n)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      have h3 : (Finset.univ ∩ ({v₁, v₂, v₃} : Finset (Fin n))).card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) h2
      have hu : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    exact ⟨x, hsub hx⟩
  obtain ⟨v₄, hv₄S, hmin⟩ := Finset.exists_min_image S w hSne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₄S
  refine ⟨v₄, hv₄S.1, hv₄S.2.1, hv₄S.2.2, ?_⟩
  intro x hx1 hx2 hx3 hx4
  have hxS : x ∈ S := by simp [S, hx1, hx2, hx3]
  exact lt_of_le_of_ne (hmin x hxS) (hw.ne hx4.symm)

/-! ### Section 2: Rotation, Base Case `n = 4`, and Case 4 Helpers -/

private theorem cwShift_inv {n : ℕ} (hn : 0 < n) (k : ℕ) (u : Fin n) :
    cwShift k (cwShift (n - k % n) u) = u := by
  rw [cwShift_add]
  have hklt : k % n < n := Nat.mod_lt k hn
  have h1 : n - k % n + k = (k / n + 1) * n := by
    have hdm := Nat.div_add_mod k n
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]; omega
  ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem cwShift_inv_left {n : ℕ} (hn : 0 < n) (k : ℕ) (u : Fin n) :
    cwShift (n - k % n) (cwShift k u) = u := by
  rw [cwShift_add, add_comm]
  have hklt : k % n < n := Nat.mod_lt k hn
  have h1 : n - k % n + k = (k / n + 1) * n := by
    have hdm := Nat.div_add_mod k n
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]; omega
  ext; rw [cwShift_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]

private theorem isExternal_rotate {n : ℕ} (hn : 0 < n) (k : ℕ) (T : Triangulation n) (u : Fin n) :
    (T.rotate (n - k % n)).IsExternal u ↔ T.IsExternal (cwShift k u) := by
  rw [Triangulation.isExternal_iff, Triangulation.isExternal_iff]
  constructor
  · intro h v hv
    apply h (cwShift (n - k % n) v)
    have hm := Triangulation.mem_diags_rotate (n - k % n) T (cwShift k u) v
    rw [cwShift_inv_left hn] at hm
    exact hm.mpr hv
  · intro h v hv
    apply h (cwShift k v)
    have hm := Triangulation.mem_diags_rotate (n - k % n) T (cwShift k u) (cwShift k v)
    rw [cwShift_inv_left hn, cwShift_inv_left hn] at hm
    exact hm.mp hv

/-- Any triangulation of a 3-gon has the single triangle `(0, 1, 2)`. -/
private theorem triangles_three (T : Triangulation 3) :
    T.triangles = {((0 : Fin 3), (1 : Fin 3), (2 : Fin 3))} := by
  ext ⟨a, b, c⟩
  simp only [Triangulation.mem_triangles_iff, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, hbc, _⟩
    have := a.isLt; have := b.isLt; have := c.isLt
    have : a.val < b.val := hab; have : b.val < c.val := hbc
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by decide, by decide, ?_, ?_, ?_⟩
    · apply Triangulation.isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
      rw [cwDist_of_le (by decide)]; decide
    · apply Triangulation.isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; left
      rw [cwDist_of_le (by decide)]; decide
    · apply Triangulation.isEdge_iff.mpr; left; rw [isBoundaryAdj_iff]; right
      rw [cwDist_of_lt_symm (by decide)]; decide

/-- Base case `n = 4` of Theorem 1.1 when `v₁ = 0`. -/
private theorem theorem_1_1_four_zero {f : TriangleWeightFn} {w : Fin 4 → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) {v₂ v₃ : Fin 4}
    (hv₁ : IsMinVert w 0) (hv₂ : IsSecondMinVert w 0 v₂) (hv₃ : IsThirdMinVert w 0 v₂ v₃)
    {T : Triangulation 4} (hopt : IsOptimal f w T) :
    T.isEdge 0 v₂ ∧ T.isEdge 0 v₃ := by
  have h01 : T.isEdge 0 1 := Triangulation.isEdge_iff.mpr (Or.inl (by
    rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le (by decide)]; decide))
  have h03 : T.isEdge 0 3 := Triangulation.isEdge_iff.mpr (Or.inl (by
    rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm (by decide)]; decide))
  by_cases h2in : (2 : Fin 4) = v₂ ∨ (2 : Fin 4) = v₃
  · by_cases h02 : T.isEdge 0 2
    · have h_all : ∀ x : Fin 4, x ≠ 0 → T.isEdge 0 x := by
        intro x hx
        have hxv : x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by
          have := x.isLt; have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); omega
        rcases hxv with h | h | h
        · have hx1 : x = 1 := Fin.ext h; simpa [hx1] using h01
        · have hx2 : x = 2 := Fin.ext h; simpa [hx2] using h02
        · have hx3 : x = 3 := Fin.ext h; simpa [hx3] using h03
      exact ⟨h_all v₂ hv₂.1, h_all v₃ hv₃.1⟩
    · exfalso
      have h02_int : IsInternalEdge s((0 : Fin 4), (2 : Fin 4)) := by
        rw [isInternalEdge_mk_iff, cwDist_of_le (by decide), cwDist_of_lt_symm (by decide)]
        decide
      have h02_not_diag : s((0 : Fin 4), (2 : Fin 4)) ∉ T.diags := fun hd ↦
        h02 (Triangulation.isEdge_iff.mpr (Or.inr hd))
      have h0_ext : T.IsExternal (0 : Fin 4) := by
        rw [Triangulation.isExternal_iff]
        intro v hv
        have hi := isInternalEdge_mk_iff.mp (T.isInternal _ hv)
        have h0v : (0 : Fin 4) < v := lt_of_le_of_ne (Nat.zero_le _) hi.1
        rw [cwDist_of_le h0v.le, cwDist_of_lt_symm h0v] at hi
        have hv2 : v = 2 := Fin.ext (by
          rcases hi with ⟨_, h1, h2⟩
          change 2 ≤ v.val - 0 at h1; change 2 ≤ 4 + 0 - v.val at h2; omega)
        exact h02_not_diag (hv2 ▸ hv)
      -- Decompose `T` by removing external vertex `0`.
      have hT_wt : triangulationWeight f w T =
          f.val (w 1) (w 2) (w 3) + f.val (w 3) (w 0) (w 1) := by
        rw [Triangulation.triangulationWeight_eq_removeEar_add f w T 0 h0_ext (by omega),
          triangulationWeight_eq_sum, triangles_three, Finset.sum_singleton]
        have h0_0 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide
        have h0_1 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
        have h0_2 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
        have hp0 : cwPrev (0 : Fin 4) = 3 := by decide
        have hn0 : cwNext (0 : Fin 4) = 1 := by decide
        simp only [Function.comp_apply, h0_0, h0_1, h0_2, hp0, hn0]
      -- Compare against `F = glueEar (fan 3) 1`, which has triangles `(0, 1, 2)` and `(0, 2, 3)`.
      let F : Triangulation 4 := Triangulation.glueEar (Triangulation.fan 3 (by omega)) 1 (by omega)
      have hF_wt : triangulationWeight f w F =
          f.val (w 0) (w 2) (w 3) + f.val (w 0) (w 1) (w 2) := by
        rw [Triangulation.triangulationWeight_glueEar f w _ 1 (by omega),
          triangulationWeight_eq_sum, triangles_three, Finset.sum_singleton]
        have h1_0 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
        have h1_1 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
        have h1_2 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
        have hp1 : cwPrev (1 : Fin 4) = 0 := by decide
        have hn1 : cwNext (1 : Fin 4) = 2 := by decide
        simp only [Function.comp_apply, h1_0, h1_1, h1_2, hp1, hn1]
      have hw01 : w 0 < w 1 := hv₁ 1 (by decide)
      have hw03 : w 0 < w 3 := hv₁ 3 (by decide)
      have hgt : w 2 < w 3 ∨ w 2 < w 1 := by
        rcases h2in with rfl | rfl
        · left; exact hv₂.2 3 (by decide) (by decide)
        · by_cases h1 : (1 : Fin 4) = v₂
          · left; exact hv₃.2.2 3 (by decide) (by rw [← h1]; decide) (by decide)
          · right; exact hv₃.2.2 1 (by decide) h1 (by decide)
      have h_lt : triangulationWeight f w F < triangulationWeight f w T := by
        rw [hF_wt, hT_wt]
        rcases hgt with h23_lt | h21_lt
        · have c1 : f.val (w 0) (w 1) (w 2) < f.val (w 3) (w 0) (w 1) := by
            rw [f.symm_cyc (w 0), f.symm_cyc (w 1)]
            exact hf.lt_of_lt_fst ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ h23_lt
          have c2 : f.val (w 0) (w 2) (w 3) < f.val (w 1) (w 2) (w 3) :=
            hf.lt_of_lt_fst ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ hw01
          linarith
        · have c1 : f.val (w 0) (w 2) (w 3) < f.val (w 3) (w 0) (w 1) := by
            rw [f.symm_cyc (w 0), f.symm_cyc (w 3), f.symm_cyc (w 0)]
            exact hf.lt_of_lt_fst ⟨2, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩ ⟨0, rfl⟩ h21_lt
          have c2 : f.val (w 0) (w 1) (w 2) < f.val (w 1) (w 2) (w 3) := by
            rw [f.symm_cyc (w 1), f.symm_cyc (w 2)]
            exact hf.lt_of_lt_fst ⟨0, rfl⟩ ⟨3, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ hw03
          linarith
      linarith [isOptimal_iff.mp hopt F]
  · push Not at h2in
    have h13 : ∀ x : Fin 4, x ≠ 0 → x ≠ 2 → T.isEdge 0 x := by
      intro x hx0 hx2
      have hxv : x.val = 1 ∨ x.val = 3 := by
        have := x.isLt
        have : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
        have : x.val ≠ 2 := fun h ↦ hx2 (Fin.ext h)
        omega
      rcases hxv with h | h
      · have hx1 : x = 1 := Fin.ext h; simpa [hx1] using h01
      · have hx3 : x = 3 := Fin.ext h; simpa [hx3] using h03
    exact ⟨h13 v₂ hv₂.1 h2in.1.symm, h13 v₃ hv₃.1 h2in.2.symm⟩

/-- Case 4 contradiction for `n + 1 ≥ 5` after rotating `v₁` to `0`: `v₁ = 0` is external,
its boundary neighbors are `v₂` and `v₄`, and `v₃` is the other boundary neighbor of `v₂`. -/
private theorem theorem_1_1_case4_zero {n : ℕ} (hn : 4 ≤ n) {f : TriangleWeightFn}
    {w : Fin (n + 1) → ℝ} (hf : f.IsMonotonicOn (Set.range w))
    {v₂ v₃ v₄ : Fin (n + 1)} (hv₁ : IsMinVert w ⟨0, by omega⟩)
    (hv₃ : IsThirdMinVert w ⟨0, by omega⟩ v₂ v₃)
    (hv₄_ne : v₄ ≠ ⟨0, by omega⟩ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃)
    {T : Triangulation (n + 1)} (hopt : IsOptimal f w T)
    (h0_ext : T.IsExternal ⟨0, by omega⟩)
    (h12 : IsBoundaryAdj ⟨0, by omega⟩ v₂) (h14 : IsBoundaryAdj ⟨0, by omega⟩ v₄)
    (h23 : IsBoundaryAdj v₂ v₃) : False := by
  let z0 : Fin (n + 1) := ⟨0, by omega⟩
  let z1 : Fin (n + 1) := ⟨1, by omega⟩
  let z2 : Fin (n + 1) := ⟨2, by omega⟩
  let zn : Fin (n + 1) := ⟨n, by omega⟩
  let zn1 : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hcwn0 : cwNext z0 = z1 := by
    ext; simp [cwNext_val, z0, z1, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  have hcwp0 : cwPrev z0 = zn := by
    ext; simp [cwPrev_val, z0, zn, Nat.mod_eq_of_lt (by omega : n < n + 1)]
  have hv₂_cases : v₂ = z1 ∨ v₂ = zn := by
    rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h | h
    · left; exact h.trans hcwn0
    · right; exact h.trans hcwp0
  have hv₄_cases : v₄ = z1 ∨ v₄ = zn := by
    rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h14 with h | h
    · left; exact h.trans hcwn0
    · right; exact h.trans hcwp0
  let T₁ : Triangulation n := T.removeEar z0 h0_ext (by omega)
  have hT_wt : triangulationWeight f w T =
      triangulationWeight f (w ∘ z0.succAbove) T₁ + f.val (w zn) (w z0) (w z1) := by
    rw [Triangulation.triangulationWeight_eq_removeEar_add f w T z0 h0_ext (by omega),
      hcwp0, hcwn0]
  rcases hv₂_cases with rfl | rfl
  · -- Case 4a: `v₂ = 1`, so `v₄ = n` and `v₃ = 2`.
    have hv₄_eq : v₄ = zn := hv₄_cases.resolve_left hv₄_ne.2.1
    have hcwn1 : cwNext z1 = z2 := by
      ext; simp [cwNext_val, z1, z2, Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
    have hcwp1 : cwPrev z1 = z0 := by
      ext; simp [cwPrev_val, z1, z0]
    have hv₃_eq : v₃ = z2 := by
      rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h23 with h | h
      · exact h.trans hcwn1
      · exfalso; exact hv₃.1 (h.trans hcwp1)
    let T' : Triangulation (n + 1) := Triangulation.glueEar T₁ z1 (by omega)
    have hT'_wt : triangulationWeight f w T' =
        triangulationWeight f (w ∘ z1.succAbove) T₁ + f.val (w z0) (w z1) (w z2) := by
      rw [Triangulation.triangulationWeight_glueEar f w T₁ z1 (by omega), hcwp1, hcwn1]
    have hpt : ∀ i : Fin n, w (z1.succAbove i) ≤ w (z0.succAbove i) := by
      intro i
      by_cases hi0 : i.val = 0
      · have h1s : z1.succAbove i = z0 := by
          ext; unfold Fin.succAbove; simp [z1, z0, Fin.lt_def, hi0]
        have h0s : z0.succAbove i = z1 := by
          ext; unfold Fin.succAbove; simp [z0, z1, hi0]
        rw [h1s, h0s]
        exact (hv₁ z1 (by intro h; have := congrArg Fin.val h; dsimp [z1, z0] at this; omega)).le
      · have heq : z1.succAbove i = z0.succAbove i := by
          ext; unfold Fin.succAbove
          have hlt1 : ¬ i.castSucc < z1 := by change ¬ i.val < 1; omega
          have hlt0 : ¬ i.castSucc < z0 := by change ¬ i.val < 0; omega
          simp [hlt1, hlt0]
        rw [heq]
    have hsum_le : triangulationWeight f (w ∘ z1.succAbove) T₁ ≤
        triangulationWeight f (w ∘ z0.succAbove) T₁ := by
      rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum]
      exact Finset.sum_le_sum fun t _ ↦ hf.le_of_le
        ⟨z1.succAbove t.1, rfl⟩ ⟨z1.succAbove t.2.1, rfl⟩ ⟨z1.succAbove t.2.2, rfl⟩
        ⟨z0.succAbove t.1, rfl⟩ ⟨z0.succAbove t.2.1, rfl⟩ ⟨z0.succAbove t.2.2, rfl⟩
        (hpt t.1) (hpt t.2.1) (hpt t.2.2)
    have hear_lt : f.val (w z0) (w z1) (w z2) < f.val (w zn) (w z0) (w z1) := by
      rw [f.symm_cyc (w z0), f.symm_cyc (w z1)]
      have hw2n : w z2 < w zn := by
        rw [← hv₃_eq, ← hv₄_eq]
        exact hv₃.2.2 v₄ hv₄_ne.1 hv₄_ne.2.1 hv₄_ne.2.2
      exact hf.lt_of_lt_fst ⟨z2, rfl⟩ ⟨zn, rfl⟩ ⟨z0, rfl⟩ ⟨z1, rfl⟩ hw2n
    linarith [isOptimal_iff.mp hopt T']
  · -- Case 4b: `v₂ = n`, so `v₄ = 1` and `v₃ = n - 1`.
    have hv₄_eq : v₄ = z1 := hv₄_cases.resolve_right hv₄_ne.2.1
    have hcwnn : cwNext zn = z0 := by
      ext; simp [cwNext_val, zn, z0, Nat.mod_self]
    have hcwpn : cwPrev zn = zn1 := by
      ext; rw [cwPrev_val]; dsimp only [zn, zn1]
      rw [show n + (n + 1) - 1 = (n - 1) + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hv₃_eq : v₃ = zn1 := by
      rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h23 with h | h
      · exfalso; exact hv₃.1 (h.trans hcwnn)
      · exact h.trans hcwpn
    let T' : Triangulation (n + 1) := Triangulation.glueEar (T₁.rotate 1) zn (by omega)
    have hT'_wt : triangulationWeight f w T' =
        triangulationWeight f (w ∘ zn.succAbove ∘ cwShift 1) T₁ +
          f.val (w zn1) (w zn) (w z0) := by
      rw [Triangulation.triangulationWeight_glueEar f w (T₁.rotate 1) zn (by omega),
        Triangulation.triangulationWeight_rotate f (w ∘ zn.succAbove) 1 T₁, hcwpn, hcwnn]
      rfl
    have hpt : ∀ i : Fin n, w (zn.succAbove (cwShift 1 i)) ≤ w (z0.succAbove i) := by
      intro i
      have hzn_s : ∀ j : Fin n, (zn.succAbove j).val = j.val := by
        intro j; unfold Fin.succAbove
        have hj : j.castSucc < zn := by change j.val < n; exact j.isLt
        simp [hj]
      have hz0_s : (z0.succAbove i).val = i.val + 1 := by
        unfold Fin.succAbove
        have h0 : ¬ i.castSucc < z0 := by change ¬ i.val < 0; omega
        simp [h0]
      by_cases hil : i.val + 1 = n
      · have h1 : zn.succAbove (cwShift 1 i) = z0 := by
          ext; rw [hzn_s, cwShift_val]; simp [z0, hil, Nat.mod_self]
        have h2 : z0.succAbove i = zn := by ext; rw [hz0_s]; simp [zn, hil]
        rw [h1, h2]
        exact (hv₁ zn (by intro h; have := congrArg Fin.val h; dsimp [zn, z0] at this; omega)).le
      · have heq : zn.succAbove (cwShift 1 i) = z0.succAbove i := by
          ext; rw [hzn_s, hz0_s, cwShift_val]
          have : i.val + 1 < n := by have := i.isLt; omega
          exact Nat.mod_eq_of_lt this
        rw [heq]
    have hsum_le : triangulationWeight f (w ∘ zn.succAbove ∘ cwShift 1) T₁ ≤
        triangulationWeight f (w ∘ z0.succAbove) T₁ := by
      rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum]
      exact Finset.sum_le_sum fun t _ ↦ hf.le_of_le
        ⟨zn.succAbove (cwShift 1 t.1), rfl⟩ ⟨zn.succAbove (cwShift 1 t.2.1), rfl⟩
        ⟨zn.succAbove (cwShift 1 t.2.2), rfl⟩
        ⟨z0.succAbove t.1, rfl⟩ ⟨z0.succAbove t.2.1, rfl⟩ ⟨z0.succAbove t.2.2, rfl⟩
        (hpt t.1) (hpt t.2.1) (hpt t.2.2)
    have hear_lt : f.val (w zn1) (w zn) (w z0) < f.val (w zn) (w z0) (w z1) := by
      rw [f.symm_cyc (w zn), f.symm_cyc (w z0)]
      have hwn1 : w zn1 < w z1 := by
        rw [← hv₃_eq, ← hv₄_eq]
        exact hv₃.2.2 v₄ hv₄_ne.1 hv₄_ne.2.1 hv₄_ne.2.2
      exact hf.lt_of_lt_fst ⟨zn1, rfl⟩ ⟨z1, rfl⟩ ⟨zn, rfl⟩ ⟨z0, rfl⟩ hwn1
    linarith [isOptimal_iff.mp hopt T']

/-! ### Section 3: Theorem 1.1 -/

/-- **Theorem 1.1 (`\label{tmonotone}`, `main.tex:224-322`)**:
Let `P(n, w)` (`n ≥ 3`) be a convex polygon with distinct vertex weights `w`, and let `f` be a
strictly monotonic triangle-weight function on `Set.range w`. In **every** optimal triangulation
`T` of `P(n, w)`, the minimum-weight vertex `v₁` is connected (`T.isEdge`) to both the second
smallest vertex `v₂` and the third smallest vertex `v₃`. -/
theorem theorem_1_1 {n : ℕ} (hn : 3 ≤ n) {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    {v₁ v₂ v₃ : Fin n} (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) {T : Triangulation n} (hopt : IsOptimal f w T) :
    T.isEdge v₁ v₂ ∧ T.isEdge v₁ v₃ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst hn3
      have hconn : ∀ a b : Fin 3, a ≠ b → T.isEdge a b := by
        intro a b hab
        apply Triangulation.isEdge_iff.mpr; left
        have hd := cwDist_add_symm hab
        have hpos1 : 0 < cwDist a b := Nat.pos_of_ne_zero fun h ↦ hab (cwDist_eq_zero_iff.mp h)
        have hpos2 : 0 < cwDist b a := Nat.pos_of_ne_zero fun h ↦ hab.symm (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff]; omega
      exact ⟨hconn v₁ v₂ hv₂.1.symm, hconn v₁ v₃ hv₃.1.symm⟩
    · by_cases hn4 : n = 4
      · subst hn4
        let k := v₁.val
        let T_r := T.rotate (4 - k % 4)
        let w_r : Fin 4 → ℝ := w ∘ cwShift k
        have hopt_r : IsOptimal f w_r T_r := Triangulation.IsOptimal.rotate hopt k
        have hfr : f.IsMonotonicOn (Set.range w_r) :=
          hf.mono (by rintro _ ⟨x, rfl⟩; exact ⟨cwShift k x, rfl⟩)
        have h0_shift : cwShift k (0 : Fin 4) = v₁ := by
          ext; simp [cwShift_val, k, Nat.mod_eq_of_lt v₁.isLt]
        let v₂' := cwShift (4 - k % 4) v₂
        let v₃' := cwShift (4 - k % 4) v₃
        have hv₂'_s : cwShift k v₂' = v₂ := cwShift_inv (by omega) k v₂
        have hv₃'_s : cwShift k v₃' = v₃ := cwShift_inv (by omega) k v₃
        have hv₁' : IsMinVert w_r 0 := by
          intro x hx
          change w (cwShift k 0) < w (cwShift k x)
          rw [h0_shift]
          exact hv₁ (cwShift k x) (fun h ↦ hx (cwShift_injective k (h.trans h0_shift.symm)))
        have hv₂' : IsSecondMinVert w_r 0 v₂' := by
          refine ⟨fun h ↦ hv₂.1 (by rw [← hv₂'_s, h, h0_shift]), ?_⟩
          intro x hx0 hx2
          change w (cwShift k v₂') < w (cwShift k x)
          rw [hv₂'_s]
          exact hv₂.2 (cwShift k x)
            (fun h ↦ hx0 (cwShift_injective k (h.trans h0_shift.symm)))
            (fun h ↦ hx2 (cwShift_injective k (h.trans hv₂'_s.symm)))
        have hv₃' : IsThirdMinVert w_r 0 v₂' v₃' := by
          refine ⟨fun h ↦ hv₃.1 (by rw [← hv₃'_s, h, h0_shift]),
            fun h ↦ hv₃.2.1 (by rw [← hv₃'_s, h, hv₂'_s]), ?_⟩
          intro x hx0 hx2 hx3
          change w (cwShift k v₃') < w (cwShift k x)
          rw [hv₃'_s]
          exact hv₃.2.2 (cwShift k x)
            (fun h ↦ hx0 (cwShift_injective k (h.trans h0_shift.symm)))
            (fun h ↦ hx2 (cwShift_injective k (h.trans hv₂'_s.symm)))
            (fun h ↦ hx3 (cwShift_injective k (h.trans hv₃'_s.symm)))
        have hres := theorem_1_1_four_zero hfr hv₁' hv₂' hv₃' hopt_r
        have hconv : ∀ a b : Fin 4, T_r.isEdge a b → T.isEdge (cwShift k a) (cwShift k b) := by
          intro a b hab
          have hm := Triangulation.isEdge_rotate (4 - k % 4) T (cwShift k a) (cwShift k b)
          rw [cwShift_inv_left (by omega), cwShift_inv_left (by omega)] at hm
          exact hm.mp hab
        exact ⟨by simpa [h0_shift, hv₂'_s] using hconv 0 v₂' hres.1,
          by simpa [h0_shift, hv₃'_s] using hconv 0 v₃' hres.2⟩
      · -- Inductive step: `n ≥ 5`, write `n = m + 1` with `4 ≤ m`.
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : 4 ≤ m := by omega
        obtain ⟨v₄, hv₄⟩ := exists_fourthMin (by omega : 4 ≤ m + 1) hw (v₁ := v₁) (v₂ := v₂)
          (v₃ := v₃)
        -- Reusable helper for removing any external node `u` and applying IH on `T - u`.
        have hrem_ih : ∀ (u : Fin (m + 1)) (hu : T.IsExternal u)
            (a b c : Fin (m + 1)), a ≠ u → b ≠ u → c ≠ u →
            (∀ x : Fin (m + 1), x ≠ u → x ≠ a → w a < w x) →
            (b ≠ a ∧ ∀ x : Fin (m + 1), x ≠ u → x ≠ a → x ≠ b → w b < w x) →
            (c ≠ a ∧ c ≠ b ∧ ∀ x : Fin (m + 1), x ≠ u → x ≠ a → x ≠ b → x ≠ c → w c < w x) →
            T.isEdge a b ∧ T.isEdge a c := by
          intro u hu a b c hau hbu hcu ha hb hc
          obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hau
          obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbu
          obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hcu
          have hopt' := Triangulation.IsOptimal.removeEar hopt hu (by omega)
          have hf' : f.IsMonotonicOn (Set.range (w ∘ u.succAbove)) :=
            hf.mono (by rintro _ ⟨x, rfl⟩; exact ⟨u.succAbove x, rfl⟩)
          have hw' : Function.Injective (w ∘ u.succAbove) :=
            hw.comp Fin.succAbove_right_injective
          have ha' : IsMinVert (w ∘ u.succAbove) a' := fun x hx ↦
            ha (u.succAbove x) (Fin.succAbove_ne u x) (Fin.succAbove_right_injective.ne hx)
          have hb' : IsSecondMinVert (w ∘ u.succAbove) a' b' :=
            ⟨fun h ↦ hb.1 (congrArg u.succAbove h), fun x hx1 hx2 ↦
              hb.2 (u.succAbove x) (Fin.succAbove_ne u x) (Fin.succAbove_right_injective.ne hx1)
                (Fin.succAbove_right_injective.ne hx2)⟩
          have hc' : IsThirdMinVert (w ∘ u.succAbove) a' b' c' :=
            ⟨fun h ↦ hc.1 (congrArg u.succAbove h), fun h ↦ hc.2.1 (congrArg u.succAbove h),
              fun x hx1 hx2 hx3 ↦ hc.2.2 (u.succAbove x) (Fin.succAbove_ne u x)
                (Fin.succAbove_right_injective.ne hx1) (Fin.succAbove_right_injective.ne hx2)
                (Fin.succAbove_right_injective.ne hx3)⟩
          have hres := ih m (by omega) (by omega) hf' hw' ha' hb' hc' hopt'
          exact ⟨(Triangulation.isEdge_removeEar_iff T u hu (by omega) a' b').mp hres.1,
            (Triangulation.isEdge_removeEar_iff T u hu (by omega) a' c').mp hres.2⟩
        obtain ⟨e₁, e₂, he_ne, he₁, he₂⟩ := Triangulation.exists_two_external (by omega) T
        -- Case 1: there is an external node `u ∉ {v₁, v₂, v₃}`.
        by_cases hcase1 : ∃ u : Fin (m + 1), T.IsExternal u ∧ u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃
        · obtain ⟨u, hu, hu1, hu2, hu3⟩ := hcase1
          exact hrem_ih u hu v₁ v₂ v₃ hu1.symm hu2.symm hu3.symm
            (fun x _ hx ↦ hv₁ x hx)
            ⟨hv₂.1, fun x _ hx1 hx2 ↦ hv₂.2 x hx1 hx2⟩
            ⟨hv₃.1, hv₃.2.1, fun x _ hx1 hx2 hx3 ↦ hv₃.2.2 x hx1 hx2 hx3⟩
        · -- Every external node belongs to `{v₁, v₂, v₃}`.
          push Not at hcase1
          have hin : ∀ u, T.IsExternal u → u = v₁ ∨ u = v₂ ∨ u = v₃ := by
            intro u hu
            by_cases h1 : u = v₁
            · exact Or.inl h1
            · by_cases h2 : u = v₂
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (hcase1 u hu h1 h2))
          have h_ext_pair : (T.IsExternal v₂ ∧ T.IsExternal v₃) ∨
              (T.IsExternal v₁ ∧ T.IsExternal v₂) ∨
              (T.IsExternal v₁ ∧ T.IsExternal v₃) := by
            rcases hin e₁ he₁ with rfl | rfl | rfl <;> rcases hin e₂ he₂ with h | h | h
            · exact absurd h.symm he_ne
            · exact Or.inr (Or.inl ⟨he₁, h ▸ he₂⟩)
            · exact Or.inr (Or.inr ⟨he₁, h ▸ he₂⟩)
            · exact Or.inr (Or.inl ⟨h ▸ he₂, he₁⟩)
            · exact absurd h.symm he_ne
            · exact Or.inl ⟨he₁, h ▸ he₂⟩
            · exact Or.inr (Or.inr ⟨h ▸ he₂, he₁⟩)
            · exact Or.inl ⟨h ▸ he₂, he₁⟩
            · exact absurd h.symm he_ne
          rcases h_ext_pair with ⟨hv2_ext, hv3_ext⟩ | ⟨hv1_ext, hv2_ext⟩ | ⟨hv1_ext, hv3_ext⟩
          · -- Case 2: `v₂` and `v₃` are external.
            have h13 : T.isEdge v₁ v₃ :=
              (hrem_ih v₂ hv2_ext v₁ v₃ v₄ hv₂.1.symm hv₃.2.1 hv₄.2.1
                (fun x _ hx ↦ hv₁ x hx)
                ⟨hv₃.1, fun x hx2 hx1 hx3 ↦ hv₃.2.2 x hx1 hx2 hx3⟩
                ⟨hv₄.1, hv₄.2.2.1, fun x hx2 hx1 hx3 hx4 ↦ hv₄.2.2.2 x hx1 hx2 hx3 hx4⟩).1
            have h12 : T.isEdge v₁ v₂ :=
              (hrem_ih v₃ hv3_ext v₁ v₂ v₄ hv₃.1.symm hv₃.2.1.symm hv₄.2.2.1
                (fun x _ hx ↦ hv₁ x hx)
                ⟨hv₂.1, fun x _ hx1 hx2 ↦ hv₂.2 x hx1 hx2⟩
                ⟨hv₄.1, hv₄.2.1, fun x hx3 hx1 hx2 hx4 ↦ hv₄.2.2.2 x hx1 hx2 hx3 hx4⟩).1
            exact ⟨h12, h13⟩
          · -- Case 3: `v₁` and `v₂` are external (impossible for `m + 1 ≥ 5`).
            exfalso
            have h1_edges := hrem_ih v₂ hv2_ext v₁ v₃ v₄ hv₂.1.symm hv₃.2.1 hv₄.2.1
              (fun x _ hx ↦ hv₁ x hx)
              ⟨hv₃.1, fun x hx2 hx1 hx3 ↦ hv₃.2.2 x hx1 hx2 hx3⟩
              ⟨hv₄.1, hv₄.2.2.1, fun x hx2 hx1 hx3 hx4 ↦ hv₄.2.2.2 x hx1 hx2 hx3 hx4⟩
            have h2_edges := hrem_ih v₁ hv1_ext v₂ v₃ v₄ hv₂.1 hv₃.1 hv₄.1
              (fun x hx1 hx2 ↦ hv₂.2 x hx1 hx2)
              ⟨hv₃.2.1, fun x hx1 hx2 hx3 ↦ hv₃.2.2 x hx1 hx2 hx3⟩
              ⟨hv₄.2.1, hv₄.2.2.1, fun x hx1 hx2 hx3 hx4 ↦ hv₄.2.2.2 x hx1 hx2 hx3 hx4⟩
            have hb13 : IsBoundaryAdj v₁ v₃ :=
              Triangulation.isExternal_iff_edge_imp_boundary.mp hv1_ext v₃ h1_edges.1
            have hb14 : IsBoundaryAdj v₁ v₄ :=
              Triangulation.isExternal_iff_edge_imp_boundary.mp hv1_ext v₄ h1_edges.2
            have hb23 : IsBoundaryAdj v₂ v₃ :=
              Triangulation.isExternal_iff_edge_imp_boundary.mp hv2_ext v₃ h2_edges.1
            have hb24 : IsBoundaryAdj v₂ v₄ :=
              Triangulation.isExternal_iff_edge_imp_boundary.mp hv2_ext v₄ h2_edges.2
            have h_eq_or_dist2 : ∀ u : Fin (m + 1), IsBoundaryAdj u v₃ → IsBoundaryAdj u v₄ →
                (cwNext u = v₃ ∧ cwPrev u = v₄) ∨ (cwPrev u = v₃ ∧ cwNext u = v₄) := by
              intro u h3 h4
              rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h3 with h3' | h3' <;>
              rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h4 with h4' | h4'
              · exact absurd (h3'.trans h4'.symm) hv₄.2.2.1.symm
              · exact Or.inl ⟨h3'.symm, h4'.symm⟩
              · exact Or.inr ⟨h3'.symm, h4'.symm⟩
              · exact absurd (h3'.trans h4'.symm) hv₄.2.2.1.symm
            have hd2 := Triangulation.cwDist_prev_next (by omega : 3 ≤ m + 1)
            rcases h_eq_or_dist2 v₁ hb13 hb14 with ⟨hn1, hp1⟩ | ⟨hp1, hn1⟩ <;>
            rcases h_eq_or_dist2 v₂ hb23 hb24 with ⟨hn2, hp2⟩ | ⟨hp2, hn2⟩
            · exact hv₂.1 (by rw [← cwNext_cwPrev v₂, hp2, ← hp1, cwNext_cwPrev])
            · have hsum := cwDist_add_symm hv₄.2.2.1.symm
              have d1 : cwDist v₄ v₃ = 2 := by rw [← hp1, ← hn1]; exact hd2 v₁
              have d2 : cwDist v₃ v₄ = 2 := by rw [← hp2, ← hn2]; exact hd2 v₂
              omega
            · have hsum := cwDist_add_symm hv₄.2.2.1.symm
              have d1 : cwDist v₃ v₄ = 2 := by rw [← hp1, ← hn1]; exact hd2 v₁
              have d2 : cwDist v₄ v₃ = 2 := by rw [← hp2, ← hn2]; exact hd2 v₂
              omega
            · exact hv₂.1 (by rw [← cwNext_cwPrev v₂, hp2, ← hp1, cwNext_cwPrev])
          · -- Case 4: `v₁` and `v₃` are external (contradicts optimality of `T`).
            exfalso
            have h1_edges := hrem_ih v₃ hv3_ext v₁ v₂ v₄ hv₃.1.symm hv₃.2.1.symm hv₄.2.2.1
              (fun x _ hx ↦ hv₁ x hx)
              ⟨hv₂.1, fun x _ hx1 hx2 ↦ hv₂.2 x hx1 hx2⟩
              ⟨hv₄.1, hv₄.2.1, fun x hx3 hx1 hx2 hx4 ↦ hv₄.2.2.2 x hx1 hx2 hx3 hx4⟩
            have h2_edges := hrem_ih v₁ hv1_ext v₂ v₃ v₄ hv₂.1 hv₃.1 hv₄.1
              (fun x hx1 hx2 ↦ hv₂.2 x hx1 hx2)
              ⟨hv₃.2.1, fun x hx1 hx2 hx3 ↦ hv₃.2.2 x hx1 hx2 hx3⟩
              ⟨hv₄.2.1, hv₄.2.2.1, fun x hx1 hx2 hx3 hx4 ↦ hv₄.2.2.2 x hx1 hx2 hx3 hx4⟩
            have hb12 : IsBoundaryAdj v₁ v₂ :=
              Triangulation.isExternal_iff_edge_imp_boundary.mp hv1_ext v₂ h1_edges.1
            have hb14 : IsBoundaryAdj v₁ v₄ :=
              Triangulation.isExternal_iff_edge_imp_boundary.mp hv1_ext v₄ h1_edges.2
            have hb23 : IsBoundaryAdj v₂ v₃ := isBoundaryAdj_symm
              (Triangulation.isExternal_iff_edge_imp_boundary.mp hv3_ext v₂
                (Triangulation.isEdge_symm h2_edges.1))
            -- Rotate `v₁` to `0` and apply `theorem_1_1_case4_zero`.
            let k := v₁.val
            let T_r := T.rotate (m + 1 - k % (m + 1))
            let w_r : Fin (m + 1) → ℝ := w ∘ cwShift k
            have hopt_r : IsOptimal f w_r T_r := Triangulation.IsOptimal.rotate hopt k
            have hfr : f.IsMonotonicOn (Set.range w_r) :=
              hf.mono (by rintro _ ⟨x, rfl⟩; exact ⟨cwShift k x, rfl⟩)
            have h0_s : cwShift k (⟨0, by omega⟩ : Fin (m + 1)) = v₁ := by
              ext; simp [cwShift_val, k, Nat.mod_eq_of_lt v₁.isLt]
            let v₂' := cwShift (m + 1 - k % (m + 1)) v₂
            let v₃' := cwShift (m + 1 - k % (m + 1)) v₃
            let v₄' := cwShift (m + 1 - k % (m + 1)) v₄
            have hv₂'_s : cwShift k v₂' = v₂ := cwShift_inv (by omega) k v₂
            have hv₃'_s : cwShift k v₃' = v₃ := cwShift_inv (by omega) k v₃
            have hv₄'_s : cwShift k v₄' = v₄ := cwShift_inv (by omega) k v₄
            have h0_ext : T_r.IsExternal ⟨0, by omega⟩ :=
              (isExternal_rotate (by omega) k T ⟨0, by omega⟩).mpr (h0_s.symm ▸ hv1_ext)
            have hv₁' : IsMinVert w_r ⟨0, by omega⟩ := by
              intro x hx; change w (cwShift k ⟨0, by omega⟩) < w (cwShift k x)
              rw [h0_s]
              exact hv₁ (cwShift k x) (fun h ↦ hx (cwShift_injective k (h.trans h0_s.symm)))
            have hv₃' : IsThirdMinVert w_r ⟨0, by omega⟩ v₂' v₃' := by
              refine ⟨fun h ↦ hv₃.1 (by rw [← hv₃'_s, h, h0_s]),
                fun h ↦ hv₃.2.1 (by rw [← hv₃'_s, h, hv₂'_s]), ?_⟩
              intro x hx0 hx2 hx3; change w (cwShift k v₃') < w (cwShift k x)
              rw [hv₃'_s]
              exact hv₃.2.2 (cwShift k x)
                (fun h ↦ hx0 (cwShift_injective k (h.trans h0_s.symm)))
                (fun h ↦ hx2 (cwShift_injective k (h.trans hv₂'_s.symm)))
                (fun h ↦ hx3 (cwShift_injective k (h.trans hv₃'_s.symm)))
            have hv₄'_ne : v₄' ≠ ⟨0, by omega⟩ ∧ v₄' ≠ v₂' ∧ v₄' ≠ v₃' :=
              ⟨fun h ↦ hv₄.1 (by rw [← hv₄'_s, h, h0_s]),
               fun h ↦ hv₄.2.1 (by rw [← hv₄'_s, h, hv₂'_s]),
               fun h ↦ hv₄.2.2.1 (by rw [← hv₄'_s, h, hv₃'_s])⟩
            have h12' : IsBoundaryAdj ⟨0, by omega⟩ v₂' := by
              rw [← isBoundaryAdj_cwShift k, h0_s, hv₂'_s]; exact hb12
            have h14' : IsBoundaryAdj ⟨0, by omega⟩ v₄' := by
              rw [← isBoundaryAdj_cwShift k, h0_s, hv₄'_s]; exact hb14
            have h23' : IsBoundaryAdj v₂' v₃' := by
              rw [← isBoundaryAdj_cwShift k, hv₂'_s, hv₃'_s]; exact hb23
            exact theorem_1_1_case4_zero hm hfr hv₁' hv₃' hv₄'_ne hopt_r h0_ext h12' h14' h23'

/-- Theorem 1.1 stated directly in terms of `rankVert w`. -/
theorem theorem_1_1_rankVert {n : ℕ} (hn : 3 ≤ n) {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    {T : Triangulation n} (hopt : IsOptimal f w T) :
    T.isEdge (rankVert w ⟨0, by omega⟩) (rankVert w ⟨1, by omega⟩) ∧
    T.isEdge (rankVert w ⟨0, by omega⟩) (rankVert w ⟨2, by omega⟩) :=
  theorem_1_1 hn hf hw (rankVert_isMinVert (by omega) hw)
    (rankVert_isSecondMinVert (by omega) hw) (rankVert_isThirdMinVert hn hw) hopt

/-- Theorem 1.1 specialized to the multiplicative triangle-weight function on positive weights. -/
theorem theorem_1_1_multiplicative {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw_pos : ∀ i : Fin n, 0 < w i) (hw : Function.Injective w)
    {v₁ v₂ v₃ : Fin n} (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) {T : Triangulation n}
    (hopt : IsOptimal multiplicativeWeight w T) :
    T.isEdge v₁ v₂ ∧ T.isEdge v₁ v₃ :=
  theorem_1_1 hn
    (multiplicativeWeight_isMonotonicOn_pos.mono (by rintro _ ⟨i, rfl⟩; exact hw_pos i))
    hw hv₁ hv₂ hv₃ hopt

/-- Theorem 1.1 specialized to the additive triangle-weight function. -/
theorem theorem_1_1_additive {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ : Fin n} (hv₁ : IsMinVert w v₁)
    (hv₂ : IsSecondMinVert w v₁ v₂) (hv₃ : IsThirdMinVert w v₁ v₂ v₃) {T : Triangulation n}
    (hopt : IsOptimal additiveWeight w T) :
    T.isEdge v₁ v₂ ∧ T.isEdge v₁ v₃ :=
  theorem_1_1 hn (additiveWeight_isMonotonic.isMonotonicOn (Set.range w))
    hw hv₁ hv₂ hv₃ hopt

/-! ### Section 4: Corollary 1.1 -/

/-- **Corollary 1.1 (`\label{cYAO}`, `main.tex:329-349`)**:
For `n ≥ 4`, distinct vertex weights `w`, and a strictly monotonic triangle-weight function `f`
on `Set.range w`, if `v₂` and `v₃` are the two boundary neighbors of `v₁`, then **every**
optimal triangulation `T` of `P(n, w)` contains either the internal diagonal `s(v₂, v₃)` or the
internal diagonal `s(v₁, v₄)`. -/
theorem corollary_1_1 {n : ℕ} (hn : 4 ≤ n) {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    {v₁ v₂ v₃ v₄ : Fin n} (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    {T : Triangulation n} (hopt : IsOptimal f w T) :
    s(v₂, v₃) ∈ T.diags ∨ s(v₁, v₄) ∈ T.diags := by
  by_cases hext : T.IsExternal v₁
  · left
    have hdiag := Triangulation.isExternal_neighbors_diag hn hext
    have hpair : s(v₂, v₃) = s(cwPrev v₁, cwNext v₁) := by
      rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12 with h2 | h2 <;>
      rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13 with h3 | h3
      · exact absurd (h2.trans h3.symm) hv₃.2.1.symm
      · rw [h2, h3, Sym2.eq_swap]
      · rw [h2, h3]
      · exact absurd (h2.trans h3.symm) hv₃.2.1.symm
    rwa [hpair]
  · right
    rw [Triangulation.isExternal_iff] at hext
    push Not at hext
    obtain ⟨u, hu_diag⟩ := hext
    by_cases hu4 : u = v₄
    · rwa [← hu4]
    · -- Rotate `v₁` to `0`, split `T` along the diagonal `s(0, k)` corresponding to `s(v₁, u)`,
      -- and apply Theorem 1.1 to the sub-polygon containing `v₄`.
      let r := v₁.val
      let T_r := T.rotate (n - r % n)
      let w_r : Fin n → ℝ := w ∘ cwShift r
      have hopt_r : IsOptimal f w_r T_r := Triangulation.IsOptimal.rotate hopt r
      have hfr : f.IsMonotonicOn (Set.range w_r) :=
        hf.mono (by rintro _ ⟨x, rfl⟩; exact ⟨cwShift r x, rfl⟩)
      have hwr : Function.Injective w_r := hw.comp (cwShift_injective r)
      let z0 : Fin n := ⟨0, by omega⟩
      have h0_s : cwShift r z0 = v₁ := by
        ext; simp [cwShift_val, r, z0, Nat.mod_eq_of_lt v₁.isLt]
      let v₂' := cwShift (n - r % n) v₂
      let v₃' := cwShift (n - r % n) v₃
      let v₄' := cwShift (n - r % n) v₄
      let u' := cwShift (n - r % n) u
      have hv₂'_s : cwShift r v₂' = v₂ := cwShift_inv (by omega) r v₂
      have hv₃'_s : cwShift r v₃' = v₃ := cwShift_inv (by omega) r v₃
      have hv₄'_s : cwShift r v₄' = v₄ := cwShift_inv (by omega) r v₄
      have hu'_s : cwShift r u' = u := cwShift_inv (by omega) r u
      have hu'_diag : s(z0, u') ∈ T_r.diags := by
        have hm := Triangulation.mem_diags_rotate (n - r % n) T v₁ u
        rw [show cwShift (n - r % n) v₁ = z0 by
          rw [← h0_s, cwShift_inv_left (by omega)]] at hm
        exact hm.mpr hu_diag
      have hu'_int := isInternalEdge_mk_iff.mp (T_r.isInternal _ hu'_diag)
      have h0u_lt : z0 < u' := lt_of_le_of_ne (Nat.zero_le _) hu'_int.1
      rw [cwDist_of_le h0u_lt.le, cwDist_of_lt_symm h0u_lt] at hu'_int
      have hk1 : 2 ≤ u'.val := by dsimp [z0] at hu'_int; omega
      have hk2 : u'.val + 2 ≤ n := by dsimp [z0] at hu'_int; omega
      let z1 : Fin n := ⟨1, by omega⟩
      let zn1 : Fin n := ⟨n - 1, by omega⟩
      have hcwn0 : cwNext z0 = z1 := by
        ext; simp [cwNext_val, z0, z1, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hcwp0 : cwPrev z0 = zn1 := by
        ext; simp [cwPrev_val, z0, zn1, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have h12' : IsBoundaryAdj z0 v₂' := by
        rw [← isBoundaryAdj_cwShift r, h0_s, hv₂'_s]; exact h12
      have h13' : IsBoundaryAdj z0 v₃' := by
        rw [← isBoundaryAdj_cwShift r, h0_s, hv₃'_s]; exact h13
      have hv23_nbr : (v₂' = z1 ∧ v₃' = zn1) ∨ (v₂' = zn1 ∧ v₃' = z1) := by
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h12' with h2 | h2 <;>
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp h13' with h3 | h3
        · exfalso; exact hv₃.2.1 (by rw [← hv₃'_s, ← hv₂'_s, h2, h3])
        · exact Or.inl ⟨h2.trans hcwn0, h3.trans hcwp0⟩
        · exact Or.inr ⟨h2.trans hcwp0, h3.trans hcwn0⟩
        · exfalso; exact hv₃.2.1 (by rw [← hv₃'_s, ← hv₂'_s, h2, h3])
      have hv₄'_ne0 : v₄' ≠ z0 := fun h ↦ hv₄.1 (by rw [← hv₄'_s, h, h0_s])
      have hv₄'_ne2 : v₄' ≠ v₂' := fun h ↦ hv₄.2.1 (by rw [← hv₄'_s, h, hv₂'_s])
      have hv₄'_ne3 : v₄' ≠ v₃' := fun h ↦ hv₄.2.2.1 (by rw [← hv₄'_s, h, hv₃'_s])
      have hv₄'_neu : v₄' ≠ u' := fun h ↦ hu4 (by rw [← hu'_s, ← h, hv₄'_s])
      have hv₄'_ne1 : v₄' ≠ z1 := by
        rcases hv23_nbr with ⟨h2, _⟩ | ⟨_, h3⟩ <;> [exact h2 ▸ hv₄'_ne2; exact h3 ▸ hv₄'_ne3]
      have hv₄'_nen : v₄' ≠ zn1 := by
        rcases hv23_nbr with ⟨_, h3⟩ | ⟨h2, _⟩ <;> [exact h3 ▸ hv₄'_ne3; exact h2 ▸ hv₄'_ne2]
      have hv₄'_val_ne : v₄'.val ≠ 0 ∧ v₄'.val ≠ 1 ∧ v₄'.val ≠ n - 1 ∧ v₄'.val ≠ u'.val :=
        ⟨fun h ↦ hv₄'_ne0 (Fin.ext h), fun h ↦ hv₄'_ne1 (Fin.ext h),
         fun h ↦ hv₄'_nen (Fin.ext h), fun h ↦ hv₄'_neu (Fin.ext h)⟩
      -- Show `T_r.isEdge z0 v₄'` by applying Theorem 1.1 to either the left or right sub-polygon.
      have h_edge_r : T_r.isEdge z0 v₄' := by
        by_cases hlt : v₄'.val < u'.val
        · -- Left sub-polygon `{0, ..., u'}` contains `z0`, `z1`, and `v₄'`, and excludes `zn1`.
          let L := leftEmb (n := n) u'.val u'.isLt
          have h0u_diag' : s(⟨0, by omega⟩, ⟨u'.val, u'.isLt⟩) ∈ T_r.diags := hu'_diag
          let T_L :=
            T_r.splitLeft u'.val hk1 u'.isLt (Triangulation.isEdge_iff.mpr (Or.inr h0u_diag'))
          have hopt_L : IsOptimal f (w_r ∘ L) T_L :=
            Triangulation.IsOptimal.splitLeft hopt_r hk1 hk2 h0u_diag'
          have hf_L : f.IsMonotonicOn (Set.range (w_r ∘ L)) :=
            hfr.mono (by rintro _ ⟨x, rfl⟩; exact ⟨L x, rfl⟩)
          have hw_L : Function.Injective (w_r ∘ L) := hwr.comp L.injective
          let a0 : Fin (u'.val + 1) := ⟨0, by omega⟩
          let a1 : Fin (u'.val + 1) := ⟨1, by omega⟩
          let a4 : Fin (u'.val + 1) := ⟨v₄'.val, by omega⟩
          have hL0 : L a0 = z0 := Fin.ext rfl
          have hL1 : L a1 = z1 := Fin.ext rfl
          have hL4 : L a4 = v₄' := Fin.ext rfl
          have hnot_zn1 : ∀ x : Fin (u'.val + 1), L x ≠ zn1 := by
            intro x hx; have := congrArg Fin.val hx
            simp only [L, leftEmb_val, zn1] at this; have := x.isLt; omega
          have ha0 : IsMinVert (w_r ∘ L) a0 := fun x hx ↦ by
            change w (cwShift r (L a0)) < w (cwShift r (L x))
            rw [hL0, h0_s]
            exact hv₁ _ (fun h ↦
              hx (L.injective ((cwShift_injective r (h.trans h0_s.symm)).trans hL0.symm)))
          have ha1 : IsSecondMinVert (w_r ∘ L) a0 a1 := by
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega, ?_⟩
            intro x hx0 hx1
            change w (cwShift r (L a1)) < w (cwShift r (L x))
            have hne_z0 : cwShift r (L x) ≠ v₁ := fun h ↦
              hx0 (L.injective ((cwShift_injective r (h.trans h0_s.symm)).trans hL0.symm))
            have hne_z1 : L x ≠ z1 := fun h ↦ hx1 (L.injective (h.trans hL1.symm))
            rcases hv23_nbr with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · rw [hL1, ← h2, hv₂'_s]
              exact hv₂.2 _ hne_z0 (fun h ↦ hne_z1 (by
                have := cwShift_injective r (h.trans hv₂'_s.symm); rwa [← h2]))
            · rw [hL1, ← h3, hv₃'_s]
              have hne_v2 : cwShift r (L x) ≠ v₂ := fun h ↦
                hnot_zn1 x (by have := cwShift_injective r (h.trans hv₂'_s.symm); rwa [← h2])
              have hne_v3 : cwShift r (L x) ≠ v₃ := fun h ↦
                hne_z1 (by have := cwShift_injective r (h.trans hv₃'_s.symm); rwa [← h3])
              exact hv₃.2.2 _ hne_z0 hne_v2 hne_v3
          have ha4 : IsThirdMinVert (w_r ∘ L) a0 a1 a4 := by
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp [a0, a4] at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp [a1, a4] at this; omega, ?_⟩
            intro x hx0 hx1 hx4
            change w (cwShift r (L a4)) < w (cwShift r (L x))
            rw [hL4, hv₄'_s]
            have hne1 : cwShift r (L x) ≠ v₁ := fun h ↦
              hx0 (L.injective ((cwShift_injective r (h.trans h0_s.symm)).trans hL0.symm))
            have hne_z1 : L x ≠ z1 := fun h ↦ hx1 (L.injective (h.trans hL1.symm))
            have hne_zn1 : L x ≠ zn1 := hnot_zn1 x
            have hne2 : cwShift r (L x) ≠ v₂ := fun h ↦ by
              have h' := cwShift_injective r (h.trans hv₂'_s.symm)
              rcases hv23_nbr with ⟨h2, _⟩ | ⟨h2, _⟩
              · exact hne_z1 (h'.trans h2)
              · exact hne_zn1 (h'.trans h2)
            have hne3 : cwShift r (L x) ≠ v₃ := fun h ↦ by
              have h' := cwShift_injective r (h.trans hv₃'_s.symm)
              rcases hv23_nbr with ⟨_, h3⟩ | ⟨_, h3⟩
              · exact hne_zn1 (h'.trans h3)
              · exact hne_z1 (h'.trans h3)
            have hne4 : cwShift r (L x) ≠ v₄ := fun h ↦
              hx4 (L.injective ((cwShift_injective r (h.trans hv₄'_s.symm)).trans hL4.symm))
            exact hv₄.2.2.2 _ hne1 hne2 hne3 hne4
          have hth := theorem_1_1 (by omega : 3 ≤ u'.val + 1) hf_L hw_L ha0 ha1 ha4 hopt_L
          have hconv := (Triangulation.isEdge_splitLeft_iff T_r u'.val hk1 u'.isLt
            (Triangulation.isEdge_iff.mpr (Or.inr h0u_diag')) a0 a4).mp hth.2
          simpa [L, hL0, hL4] using hconv
        · -- Right sub-polygon `{0, u', ..., n - 1}` contains `z0`, `zn1`, and `v₄'`, excludes `z1`.
          have hgt : u'.val < v₄'.val := by omega
          let R := rightEmb (n := n) u'.val (by omega) (by omega)
          have h0u_diag' : s(⟨0, by omega⟩, ⟨u'.val, u'.isLt⟩) ∈ T_r.diags := hu'_diag
          let T_R := T_r.splitRight u'.val hk1 hk2 h0u_diag'
          have hopt_R : IsOptimal f (w_r ∘ R) T_R :=
            Triangulation.IsOptimal.splitRight hopt_r hk1 hk2 h0u_diag'
          have hf_R : f.IsMonotonicOn (Set.range (w_r ∘ R)) :=
            hfr.mono (by rintro _ ⟨x, rfl⟩; exact ⟨R x, rfl⟩)
          have hw_R : Function.Injective (w_r ∘ R) := hwr.comp R.injective
          let b0 : Fin (n - u'.val + 1) := ⟨0, by omega⟩
          let bn : Fin (n - u'.val + 1) := ⟨n - u'.val, by omega⟩
          let b4 : Fin (n - u'.val + 1) := ⟨v₄'.val - u'.val + 1, by have := v₄'.isLt; omega⟩
          have hR0 : R b0 = z0 := by ext; simp [R, rightEmb_val, b0, z0]
          have hRn : R bn = zn1 := by
            ext; simp only [R, rightEmb_val, bn, zn1]
            have : n - u'.val ≠ 0 := by omega
            simp only [this, ↓reduceIte]; omega
          have hR4 : R b4 = v₄' := by
            ext; simp only [R, rightEmb_val, b4]
            simp only [Nat.add_one_ne_zero, ↓reduceIte]; omega
          have hnot_z1 : ∀ x : Fin (n - u'.val + 1), R x ≠ z1 := by
            intro x hx; have := congrArg Fin.val hx
            simp only [R, rightEmb_val, z1] at this; split_ifs at this; omega
          have hb0 : IsMinVert (w_r ∘ R) b0 := fun x hx ↦ by
            change w (cwShift r (R b0)) < w (cwShift r (R x))
            rw [hR0, h0_s]
            exact hv₁ _ (fun h ↦
              hx (R.injective ((cwShift_injective r (h.trans h0_s.symm)).trans hR0.symm)))
          have hbn : IsSecondMinVert (w_r ∘ R) b0 bn := by
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp [b0, bn] at this; omega, ?_⟩
            intro x hx0 hxn
            change w (cwShift r (R bn)) < w (cwShift r (R x))
            have hne_z0 : cwShift r (R x) ≠ v₁ := fun h ↦
              hx0 (R.injective ((cwShift_injective r (h.trans h0_s.symm)).trans hR0.symm))
            have hne_zn1 : R x ≠ zn1 := fun h ↦ hxn (R.injective (h.trans hRn.symm))
            rcases hv23_nbr with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · rw [hRn, ← h3, hv₃'_s]
              have hne_v2 : cwShift r (R x) ≠ v₂ := fun h ↦
                hnot_z1 x (by have := cwShift_injective r (h.trans hv₂'_s.symm); rwa [← h2])
              have hne_v3 : cwShift r (R x) ≠ v₃ := fun h ↦
                hne_zn1 (by have := cwShift_injective r (h.trans hv₃'_s.symm); rwa [← h3])
              exact hv₃.2.2 _ hne_z0 hne_v2 hne_v3
            · rw [hRn, ← h2, hv₂'_s]
              exact hv₂.2 _ hne_z0 (fun h ↦ hne_zn1 (by
                have := cwShift_injective r (h.trans hv₂'_s.symm); rwa [← h2]))
          have hb4 : IsThirdMinVert (w_r ∘ R) b0 bn b4 := by
            refine ⟨by intro h; have := congrArg Fin.val h; dsimp [b0, b4] at this; omega,
              by intro h; have := congrArg Fin.val h; dsimp [bn, b4] at this; omega, ?_⟩
            intro x hx0 hxn hx4
            change w (cwShift r (R b4)) < w (cwShift r (R x))
            rw [hR4, hv₄'_s]
            have hne1 : cwShift r (R x) ≠ v₁ := fun h ↦
              hx0 (R.injective ((cwShift_injective r (h.trans h0_s.symm)).trans hR0.symm))
            have hne_zn1 : R x ≠ zn1 := fun h ↦ hxn (R.injective (h.trans hRn.symm))
            have hne_z1 : R x ≠ z1 := hnot_z1 x
            have hne2 : cwShift r (R x) ≠ v₂ := fun h ↦ by
              have h' := cwShift_injective r (h.trans hv₂'_s.symm)
              rcases hv23_nbr with ⟨h2, _⟩ | ⟨h2, _⟩
              · exact hne_z1 (h'.trans h2)
              · exact hne_zn1 (h'.trans h2)
            have hne3 : cwShift r (R x) ≠ v₃ := fun h ↦ by
              have h' := cwShift_injective r (h.trans hv₃'_s.symm)
              rcases hv23_nbr with ⟨_, h3⟩ | ⟨_, h3⟩
              · exact hne_zn1 (h'.trans h3)
              · exact hne_z1 (h'.trans h3)
            have hne4 : cwShift r (R x) ≠ v₄ := fun h ↦
              hx4 (R.injective ((cwShift_injective r (h.trans hv₄'_s.symm)).trans hR4.symm))
            exact hv₄.2.2.2 _ hne1 hne2 hne3 hne4
          have hth := theorem_1_1 (by omega : 3 ≤ n - u'.val + 1) hf_R hw_R hb0 hbn hb4 hopt_R
          have hconv := (Triangulation.isEdge_splitRight_iff T_r u'.val hk1 hk2 h0u_diag'
            b0 b4).mp hth.2
          simpa [R, hR0, hR4] using hconv
      -- Convert `T_r.isEdge z0 v₄'` back to `s(v₁, v₄) ∈ T.diags`.
      have h_edge : T.isEdge v₁ v₄ := by
        have hm := Triangulation.isEdge_rotate (n - r % n) T v₁ v₄
        rw [show cwShift (n - r % n) v₁ = z0 by rw [← h0_s, cwShift_inv_left (by omega)]] at hm
        exact hm.mp h_edge_r
      rcases Triangulation.isEdge_iff.mp h_edge with hbd | hd
      · exfalso
        have hbd' : IsBoundaryAdj z0 v₄' := by
          rw [← isBoundaryAdj_cwShift r, h0_s, hv₄'_s]; exact hbd
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp hbd' with h | h
        · exact hv₄'_ne1 (h.trans hcwn0)
        · exact hv₄'_nen (h.trans hcwp0)
      · exact hd

/-- Corollary 1.1 stated directly in terms of `rankVert w`. -/
theorem corollary_1_1_rankVert {n : ℕ} (hn : 4 ≤ n) {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    (h12 : IsBoundaryAdj (rankVert w ⟨0, by omega⟩) (rankVert w ⟨1, by omega⟩))
    (h13 : IsBoundaryAdj (rankVert w ⟨0, by omega⟩) (rankVert w ⟨2, by omega⟩))
    {T : Triangulation n} (hopt : IsOptimal f w T) :
    s(rankVert w ⟨1, by omega⟩, rankVert w ⟨2, by omega⟩) ∈ T.diags ∨
    s(rankVert w ⟨0, by omega⟩, rankVert w ⟨3, by omega⟩) ∈ T.diags :=
  corollary_1_1 hn hf hw (rankVert_isMinVert (by omega) hw)
    (rankVert_isSecondMinVert (by omega) hw) (rankVert_isThirdMinVert (by omega) hw)
    (rankVert_isFourthMinVert hn hw) h12 h13 hopt

/-- Corollary 1.1 specialized to the multiplicative triangle-weight function on positive weights. -/
theorem corollary_1_1_multiplicative {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw_pos : ∀ i : Fin n, 0 < w i) (hw : Function.Injective w)
    {v₁ v₂ v₃ v₄ : Fin n} (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    {T : Triangulation n} (hopt : IsOptimal multiplicativeWeight w T) :
    s(v₂, v₃) ∈ T.diags ∨ s(v₁, v₄) ∈ T.diags :=
  corollary_1_1 hn
    (multiplicativeWeight_isMonotonicOn_pos.mono (by rintro _ ⟨i, rfl⟩; exact hw_pos i))
    hw hv₁ hv₂ hv₃ hv₄ h12 h13 hopt

/-- Corollary 1.1 specialized to the additive triangle-weight function. -/
theorem corollary_1_1_additive {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ v₄ : Fin n} (hv₁ : IsMinVert w v₁)
    (hv₂ : IsSecondMinVert w v₁ v₂) (hv₃ : IsThirdMinVert w v₁ v₂ v₃)
    (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    {T : Triangulation n} (hopt : IsOptimal additiveWeight w T) :
    s(v₂, v₃) ∈ T.diags ∨ s(v₁, v₄) ∈ T.diags :=
  corollary_1_1 hn (additiveWeight_isMonotonic.isMonotonicOn (Set.range w))
    hw hv₁ hv₂ hv₃ hv₄ h12 h13 hopt

/-! ### Section 5: Non-Vacuity Witness -/

/-- Non-degenerate 5-gon witness demonstrating that all hypotheses of Theorem 1.1 and
Corollary 1.1 are jointly satisfiable for both multiplicative and additive weights. -/
theorem monotone_nonvacuity_witness_five :
    ∃ (w : Fin 5 → ℝ) (v₁ v₂ v₃ v₄ : Fin 5) (T_mul T_add : Triangulation 5),
      (∀ i, 0 < w i) ∧ Function.Injective w ∧
      IsMinVert w v₁ ∧ IsSecondMinVert w v₁ v₂ ∧
      IsThirdMinVert w v₁ v₂ v₃ ∧ IsFourthMinVert w v₁ v₂ v₃ v₄ ∧
      IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃ ∧
      IsOptimal multiplicativeWeight w T_mul ∧ IsOptimal additiveWeight w T_add := by
  let w : Fin 5 → ℝ := ![1, 2, 4, 5, 3]
  have hw_pos : ∀ i : Fin 5, 0 < w i := by
    intro i; fin_cases i <;> norm_num [w]
  have hw_inj : Function.Injective w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w]
  obtain ⟨T_mul, hmul⟩ := exists_isOptimal multiplicativeWeight w (by omega)
  obtain ⟨T_add, hadd⟩ := exists_isOptimal additiveWeight w (by omega)
  refine ⟨w, 0, 1, 4, 2, T_mul, T_add, hw_pos, hw_inj, ?_, ?_, ?_, ?_, ?_, ?_, hmul, hadd⟩
  · intro x hx; fin_cases x <;> simp_all [w]
  · refine ⟨by decide, fun x hx1 hx2 ↦ ?_⟩; fin_cases x <;> simp_all [w] <;> norm_num
  · refine ⟨by decide, by decide, fun x hx1 hx2 hx3 ↦ ?_⟩
    fin_cases x <;> simp_all [w] <;> norm_num
  · refine ⟨by decide, by decide, by decide, fun x hx1 hx2 hx3 hx4 ↦ ?_⟩
    fin_cases x <;> simp_all [w]; norm_num
  · rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le (by decide)]; decide
  · rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm (by decide)]; decide

end Papers.arxiv_2104_01777
