module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16112.AVLFurthest
public import Papers.arxiv_2106_16112.RandomProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Gonzalez Algorithm (Algorithm 5 & Lemma 3.13)

This module formalizes **Algorithm 5** and
**Lemma 3.13**, maintaining an `O(k √(log q))`-coreset of size
`≤ k + 1` for Euclidean `k`-Center under adaptive updates from a fixed universe `A` (`|A| ≤ q`).
-/

public section

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Cslib.DataStructure

namespace Papers.arxiv_2106_16112

/-! ### Algorithm 5 & Lemma 3.13 -/

/-- Lexicographic strict order on `Fin m → ℝ` used only to break ties between distinct points in
`ℝ^m` sharing the same 1D projection inside `AVLTree`. -/
def vecLt {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ i : Fin m, (∀ j : Fin m, j < i → x.ofLp j = y.ofLp j) ∧ x.ofLp i < y.ofLp i

theorem vecLt_irrefl {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ¬ vecLt x x := by
  rintro ⟨i, _, hlt⟩
  exact lt_irrefl _ hlt

theorem vecLt_trans {m : ℕ} {x y z : EuclideanSpace ℝ (Fin m)}
    (hxy : vecLt x y) (hyz : vecLt y z) : vecLt x z := by
  obtain ⟨i, hi_eq, hi_lt⟩ := hxy
  obtain ⟨j, hj_eq, hj_lt⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun r hr ↦ (hi_eq r hr).trans (hj_eq r (hr.trans hij)), ?_⟩
    rw [← hj_eq i hij]
    exact hi_lt
  · exact ⟨i, fun r hr ↦ (hi_eq r hr).trans (hj_eq r hr), hi_lt.trans hj_lt⟩
  · refine ⟨j, fun r hr ↦ (hi_eq r (hr.trans hji)).trans (hj_eq r hr), ?_⟩
    rw [hi_eq j hji]
    exact hj_lt

theorem vecLt_trichotomy {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    vecLt x y ∨ x = y ∨ vecLt y x := by
  classical
  let diff := Finset.univ.filter fun i : Fin m ↦ x.ofLp i ≠ y.ofLp i
  by_cases hne : diff.Nonempty
  · let i := diff.min' hne
    have hi_mem : i ∈ diff := Finset.min'_mem diff hne
    have hi_ne : x.ofLp i ≠ y.ofLp i := (Finset.mem_filter.1 hi_mem).2
    have hi_pre : ∀ j : Fin m, j < i → x.ofLp j = y.ofLp j := by
      intro j hj
      by_contra hne'
      have hj_mem : j ∈ diff := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne'⟩
      exact not_le_of_gt hj (Finset.min'_le diff j hj_mem)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl ⟨i, hi_pre, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj ↦ (hi_pre j hj).symm, hgt⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine Or.inr (Or.inl ?_)
    ext i
    by_contra hne'
    have hi_mem : i ∈ diff := Finset.mem_filter.2 ⟨Finset.mem_univ i, hne'⟩
    rw [hne] at hi_mem
    exact Finset.notMem_empty i hi_mem

/-- Entry `(proj, point)` stored inside each 1D AVL tree `𝒯_v` of Algorithm 5, ordered
lexicographically by `proj : ℝ` and then by `point : EuclideanSpace ℝ (Fin m)`. -/
@[ext]
structure ProjectedPoint (m : ℕ) where
  /-- Scalar 1D projection `⟪point, v⟫`. -/
  proj : ℝ
  /-- Original `m`-dimensional point. -/
  point : EuclideanSpace ℝ (Fin m)

/-- Lexicographic linear order on `ProjectedPoint m` (primary key `proj`, tie-breaker `vecLt`). -/
noncomputable instance instLinearOrderProjectedPoint (m : ℕ) : LinearOrder (ProjectedPoint m) := by
  classical
  let ltRel : ProjectedPoint m → ProjectedPoint m → Prop :=
    fun a b ↦ a.proj < b.proj ∨ (a.proj = b.proj ∧ vecLt a.point b.point)
  have hlt_irrefl : ∀ a, ¬ ltRel a a := by
    intro a h
    rcases h with h | ⟨_, hv⟩
    · exact lt_irrefl _ h
    · exact vecLt_irrefl a.point hv
  have hlt_trans : ∀ a b c, ltRel a b → ltRel b c → ltRel a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨heq1, hv1⟩
    · rcases hbc with h2 | ⟨heq2, _⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (heq2 ▸ h1)
    · rcases hbc with h2 | ⟨heq2, hv2⟩
      · exact Or.inl (heq1.symm ▸ h2)
      · exact Or.inr ⟨heq1.trans heq2, vecLt_trans hv1 hv2⟩
  have hlt_trich : ∀ a b, ltRel a b ∨ a = b ∨ ltRel b a := by
    intro a b
    rcases lt_trichotomy a.proj b.proj with h | heq | h
    · exact Or.inl (Or.inl h)
    · rcases vecLt_trichotomy a.point b.point with hv | hp | hv
      · exact Or.inl (Or.inr ⟨heq, hv⟩)
      · exact Or.inr (Or.inl (ProjectedPoint.ext heq hp))
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hv⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  let leRel : ProjectedPoint m → ProjectedPoint m → Prop := fun a b ↦ ltRel a b ∨ a = b
  refine
    { le := leRel
      lt := ltRel
      le_refl := fun a ↦ Or.inr rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with hab | rfl
        · rcases hbc with hbc | rfl
          · exact Or.inl (hlt_trans a b c hab hbc)
          · exact Or.inl hab
        · exact hbc
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro h
          refine ⟨Or.inl h, fun hba ↦ ?_⟩
          rcases hba with hba | rfl
          · exact hlt_irrefl _ (hlt_trans _ _ _ h hba)
          · exact hlt_irrefl _ h
        · rintro ⟨h | rfl, hnot⟩
          · exact h
          · exact absurd (Or.inr rfl) hnot
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with hab | rfl
        · rcases hba with hba | rfl
          · exact absurd (hlt_trans a b a hab hba) (hlt_irrefl a)
          · rfl
        · rfl
      le_total := fun a b ↦ by
        rcases hlt_trich a b with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h)
      toDecidableLE := Classical.decRel _ }

/-- The projection key `ProjectedPoint.proj` is monotone under the lexicographic order. -/
theorem monotone_projectedPoint_proj (m : ℕ) : Monotone (ProjectedPoint.proj (m := m)) := by
  intro a b hab
  rcases hab with (hlt | ⟨heq, _⟩) | rfl
  · exact hlt.le
  · exact heq.le
  · exact le_rfl

/-- State of Algorithm 5 (`\label{alg:dynamicI_full}`, Dynamic Gonzalez's algorithm) in `ℝ^m`
using `l` random projection vectors `vectors : Fin l → EuclideanSpace ℝ (Fin m)` and `l`
height-balanced AVL trees `trees : Fin l → AVLTree (ProjectedPoint m)`. -/
@[ext]
structure DynamicGonzalezState (m l : ℕ) where
  /-- Fixed random projection directions `v_1, ..., v_l ∈ ℝ^m`. -/
  vectors : Fin l → EuclideanSpace ℝ (Fin m)
  /-- 1D AVL tree `𝒯_r` storing `{⟨⟪x, v_r⟫, x⟩ | x ∈ points}`. -/
  trees : Fin l → AVLTree (ProjectedPoint m)
  /-- Current active point set `P ⊆ ℝ^m`. -/
  points : Finset (EuclideanSpace ℝ (Fin m))

/-- Structural invariant of `DynamicGonzalezState`: every tree is a valid AVL tree whose elements
are exactly the projections of `st.points` along `st.vectors r`. -/
def DynamicGonzalezState.ValidInv {m l : ℕ} (st : DynamicGonzalezState m l) : Prop :=
  ∀ r : Fin l, AVLTree.Valid (st.trees r) ∧
    AVLTree.elements (st.trees r) = st.points.image (fun x ↦ ⟨⟪x, st.vectors r⟫, x⟩)

/-- `Init` of Algorithm 5 (`main.tex:1021-1025`). -/
def DynamicGonzalezState.init {m l : ℕ} (V : Fin l → EuclideanSpace ℝ (Fin m)) :
    DynamicGonzalezState m l :=
  ⟨V, fun _ ↦ .nil, ∅⟩

/-- Point insertion into Algorithm 5 (`main.tex:1026-1029`). -/
noncomputable def DynamicGonzalezState.insertPoint {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) : DynamicGonzalezState m l :=
  ⟨st.vectors,
   fun r ↦ AVLTree.insert ⟨⟪x, st.vectors r⟫, x⟩ (st.trees r),
   insert x st.points⟩

/-- Point deletion from Algorithm 5 (`main.tex:1026-1029`). -/
noncomputable def DynamicGonzalezState.deletePoint {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) : DynamicGonzalezState m l :=
  ⟨st.vectors,
   fun r ↦ AVLTree.erase ⟨⟪x, st.vectors r⟫, x⟩ (st.trees r),
   st.points.erase x⟩

/-- Dynamic point update operation (`true` = insert, `false` = delete). -/
abbrev DynamicUpdateOp (α : Type*) := Bool × α

/-- Apply a single insertion or deletion to `DynamicGonzalezState`. -/
noncomputable def DynamicGonzalezState.applyUpdate {m l : ℕ} (st : DynamicGonzalezState m l)
    (op : DynamicUpdateOp (EuclideanSpace ℝ (Fin m))) : DynamicGonzalezState m l :=
  if op.1 then st.insertPoint op.2 else st.deletePoint op.2

/-- Apply a sequence of adaptive updates to `DynamicGonzalezState`. -/
noncomputable def DynamicGonzalezState.applyUpdates {m l : ℕ} (st : DynamicGonzalezState m l)
    (ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m)))) : DynamicGonzalezState m l :=
  ops.foldl DynamicGonzalezState.applyUpdate st

/-- AVL tree internal-node visits incurred by a single update operation. -/
noncomputable def DynamicGonzalezState.updateTreeVisits {m l : ℕ} (st : DynamicGonzalezState m l)
    (op : DynamicUpdateOp (EuclideanSpace ℝ (Fin m))) : ℕ :=
  if op.1 then
    ∑ r : Fin l, AVLTree.searchVisits ⟨⟪op.2, st.vectors r⟫, op.2⟩ (st.trees r)
  else
    ∑ r : Fin l, AVLTree.eraseVisits ⟨⟪op.2, st.vectors r⟫, op.2⟩ (st.trees r)

/-- Inner-product coordinate ops incurred by a single update (`l` inner products in `ℝ^m`). -/
def DynamicGonzalezState.updateInnerProdOps (m l : ℕ) : ℕ := l * m

theorem DynamicGonzalezState.updateInnerProdOps_eq (m l : ℕ) :
    DynamicGonzalezState.updateInnerProdOps m l = l * m := by rfl

theorem DynamicGonzalezState.points_init {m l : ℕ} (V : Fin l → EuclideanSpace ℝ (Fin m)) :
    (DynamicGonzalezState.init V).points = ∅ := by rfl

theorem DynamicGonzalezState.points_insertPoint {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) :
    (st.insertPoint x).points = insert x st.points := by rfl

theorem DynamicGonzalezState.points_deletePoint {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) :
    (st.deletePoint x).points = st.points.erase x := by rfl

theorem DynamicGonzalezState.vectors_insertPoint {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) :
    (st.insertPoint x).vectors = st.vectors := by rfl

theorem DynamicGonzalezState.vectors_deletePoint {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) :
    (st.deletePoint x).vectors = st.vectors := by rfl

theorem DynamicGonzalezState.applyUpdate_true {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) :
    st.applyUpdate (true, x) = st.insertPoint x := by
  simp [applyUpdate]

theorem DynamicGonzalezState.applyUpdate_false {m l : ℕ} (st : DynamicGonzalezState m l)
    (x : EuclideanSpace ℝ (Fin m)) :
    st.applyUpdate (false, x) = st.deletePoint x := by
  simp [applyUpdate]

theorem DynamicGonzalezState.applyUpdates_nil {m l : ℕ} (st : DynamicGonzalezState m l) :
    st.applyUpdates [] = st := by rfl

theorem DynamicGonzalezState.applyUpdates_append_singleton {m l : ℕ}
    (st : DynamicGonzalezState m l) (ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m))))
    (op : DynamicUpdateOp (EuclideanSpace ℝ (Fin m))) :
    st.applyUpdates (ops ++ [op]) = (st.applyUpdates ops).applyUpdate op := by
  simp [applyUpdates]

theorem DynamicGonzalezState.validInv_init {m l : ℕ} (V : Fin l → EuclideanSpace ℝ (Fin m)) :
    (DynamicGonzalezState.init V).ValidInv := by
  intro r
  exact ⟨AVLTree.valid_nil, by simp [init]⟩

theorem DynamicGonzalezState.validInv_insertPoint {m l : ℕ} {st : DynamicGonzalezState m l}
    (h : st.ValidInv) (x : EuclideanSpace ℝ (Fin m)) :
    (st.insertPoint x).ValidInv := by
  classical
  intro r
  obtain ⟨hv, hel⟩ := h r
  refine ⟨AVLTree.valid_insert hv _, ?_⟩
  simp only [insertPoint, AVLTree.elements_insert]
  rw [hel, Finset.image_insert]

theorem DynamicGonzalezState.validInv_deletePoint {m l : ℕ} {st : DynamicGonzalezState m l}
    (h : st.ValidInv) (x : EuclideanSpace ℝ (Fin m)) :
    (st.deletePoint x).ValidInv := by
  classical
  intro r
  obtain ⟨hv, hel⟩ := h r
  refine ⟨AVLTree.valid_erase hv _, ?_⟩
  simp only [deletePoint, AVLTree.elements_erase hv.ordered]
  rw [hel]
  have hinj : Function.Injective (fun y : EuclideanSpace ℝ (Fin m) ↦
      (⟨⟪y, st.vectors r⟫, y⟩ : ProjectedPoint m)) := fun y₁ y₂ hEq ↦ by
    exact congrArg ProjectedPoint.point hEq
  ext p
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, y, hy, rfl⟩
    exact ⟨y, ⟨fun hyx ↦ hne (by subst hyx; rfl), hy⟩, rfl⟩
  · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
    exact ⟨fun hEq ↦ hyx (hinj hEq), y, hy, rfl⟩

theorem DynamicGonzalezState.validInv_applyUpdate {m l : ℕ} {st : DynamicGonzalezState m l}
    (h : st.ValidInv) (op : DynamicUpdateOp (EuclideanSpace ℝ (Fin m))) :
    (st.applyUpdate op).ValidInv := by
  unfold applyUpdate
  split_ifs
  · exact DynamicGonzalezState.validInv_insertPoint h op.2
  · exact DynamicGonzalezState.validInv_deletePoint h op.2

theorem DynamicGonzalezState.validInv_applyUpdates {m l : ℕ} {st : DynamicGonzalezState m l}
    (h : st.ValidInv) (ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m)))) :
    (st.applyUpdates ops).ValidInv := by
  induction ops generalizing st with
  | nil => exact h
  | cons op rest ih => exact ih (DynamicGonzalezState.validInv_applyUpdate h op)

theorem DynamicGonzalezState.vectors_applyUpdates {m l : ℕ} (st : DynamicGonzalezState m l)
    (ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m)))) :
    (st.applyUpdates ops).vectors = st.vectors := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    rw [applyUpdates, List.foldl_cons]
    refine (ih (st.applyUpdate op)).trans ?_
    unfold applyUpdate
    split_ifs <;> rfl

theorem DynamicGonzalezState.points_subset_of_applyUpdates {m l : ℕ}
    {st : DynamicGonzalezState m l} {A : Finset (EuclideanSpace ℝ (Fin m))}
    (hsub : st.points ⊆ A) (ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m))))
    (hops : ∀ op ∈ ops, op.1 = true → op.2 ∈ A) :
    (st.applyUpdates ops).points ⊆ A := by
  induction ops generalizing st with
  | nil => exact hsub
  | cons op rest ih =>
    apply ih
    · unfold applyUpdate
      split_ifs with h1
      · intro x hx
        simp only [insertPoint] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact hops op (by simp) h1
        · exact hsub hx'
      · intro x hx
        simp only [deletePoint] at hx
        exact hsub (Finset.mem_of_mem_erase hx)
    · intro op' hop' h1
      exact hops op' (List.mem_cons_of_mem op hop') h1

theorem DynamicGonzalezState.updateTreeVisits_le {m l : ℕ} {st : DynamicGonzalezState m l}
    (h : st.ValidInv) {q : ℕ} (hq : st.points.card ≤ q)
    (op : DynamicUpdateOp (EuclideanSpace ℝ (Fin m))) :
    st.updateTreeVisits op ≤ 2 * l * Nat.log 2 (q + 1) := by
  classical
  have hcard : ∀ r : Fin l, (AVLTree.elements (st.trees r)).card ≤ q := by
    intro r
    rw [(h r).2]
    exact Finset.card_image_le.trans hq
  have hheight : ∀ r : Fin l, (st.trees r).cachedHeight ≤ 2 * Nat.log 2 (q + 1) := by
    intro r
    calc (st.trees r).cachedHeight
        ≤ 2 * Nat.log 2 ((AVLTree.elements (st.trees r)).card + 1) :=
          (h r).1.cachedHeight_le_two_mul_log
      _ ≤ 2 * Nat.log 2 (q + 1) :=
          Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right (hcard r) 1))
  unfold updateTreeVisits
  split_ifs
  · calc ∑ r : Fin l, AVLTree.searchVisits ⟨⟪op.2, st.vectors r⟫, op.2⟩ (st.trees r)
        ≤ ∑ r : Fin l, (st.trees r).cachedHeight :=
          Finset.sum_le_sum fun r _ ↦
            AVLTree.searchVisits_le_cachedHeight (h r).1.heightConsistent _
      _ ≤ ∑ _r : Fin l, 2 * Nat.log 2 (q + 1) := Finset.sum_le_sum fun r _ ↦ hheight r
      _ = 2 * l * Nat.log 2 (q + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  · calc ∑ r : Fin l, AVLTree.eraseVisits ⟨⟪op.2, st.vectors r⟫, op.2⟩ (st.trees r)
        ≤ ∑ r : Fin l, (st.trees r).cachedHeight :=
          Finset.sum_le_sum fun r _ ↦ AVLTree.eraseVisits_le_cachedHeight (h r).1.heightConsistent _
      _ ≤ ∑ _r : Fin l, 2 * Nat.log 2 (q + 1) := Finset.sum_le_sum fun r _ ↦ hheight r
      _ = 2 * l * Nat.log 2 (q + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- One greedy step of `Get-Coreset` (Algorithm 5, lines 1033–1038): query `𝒯_r.Furthest(⟨Q, v_r⟩)`
for every `r : Fin l`, and return the candidate `x_{v*}` maximizing `metricDistToSet · Q`. -/
noncomputable def DynamicGonzalezState.nextCenter {m l : ℕ} (st : DynamicGonzalezState m l)
    (Q : Finset (EuclideanSpace ℝ (Fin m))) : Option (EuclideanSpace ℝ (Fin m)) :=
  let cands : List (EuclideanSpace ℝ (Fin m)) :=
    (List.finRange l).filterMap fun r ↦
      let Qproj : Finset ℝ := Q.image fun c ↦ ⟪c, st.vectors r⟫
      (furthestQuery ProjectedPoint.proj (st.trees r) Qproj).map ProjectedPoint.point
  if Q.Nonempty then
    argmaxList (fun x ↦ metricDistToSet x Q) cands
  else
    cands.head?

/-- Recursive builder for `Get-Coreset` performing `n` greedy steps of Algorithm 5. -/
noncomputable def DynamicGonzalezState.getCoresetListAux {m l : ℕ}
    (st : DynamicGonzalezState m l) : ℕ → List (EuclideanSpace ℝ (Fin m))
  | 0 => []
  | n + 1 =>
    let acc := st.getCoresetListAux n
    match st.nextCenter acc.toFinset with
    | some x => acc ++ [x]
    | none => acc

/-- Exact traversal produced by `Get-Coreset(k)` (Algorithm 5, lines 1030–1041): returns the
sequence of up to `k + 1` selected centers as a list. -/
noncomputable def DynamicGonzalezState.getCoresetList {m l : ℕ} (st : DynamicGonzalezState m l)
    (k : ℕ) : List (EuclideanSpace ℝ (Fin m)) :=
  st.getCoresetListAux (k + 1)

/-- `Get-Coreset(k)` of Algorithm 5 (`main.tex:1030-1041`). -/
noncomputable def DynamicGonzalezState.getCoreset {m l : ℕ} (st : DynamicGonzalezState m l)
    (k : ℕ) : Finset (EuclideanSpace ℝ (Fin m)) :=
  (st.getCoresetList k).toFinset

/-- Single-step AVL tree visits for `Get-Coreset` given current center set `Q`. -/
noncomputable def DynamicGonzalezState.getCoresetStepVisits {m l : ℕ}
    (st : DynamicGonzalezState m l) (Q : Finset (EuclideanSpace ℝ (Fin m))) : ℕ :=
  ∑ r : Fin l, furthestQueryVisits ProjectedPoint.proj (st.trees r)
    (Q.image fun c ↦ ⟪c, st.vectors r⟫)

/-- Recursive accumulator `(centers, totalVisits)` for `n` iterations of `Get-Coreset`. -/
noncomputable def DynamicGonzalezState.getCoresetVisitsAux {m l : ℕ}
    (st : DynamicGonzalezState m l) : ℕ → List (EuclideanSpace ℝ (Fin m)) × ℕ
  | 0 => ([], 0)
  | n + 1 =>
    let acc := st.getCoresetVisitsAux n
    let v := st.getCoresetStepVisits acc.1.toFinset
    match st.nextCenter acc.1.toFinset with
    | some x => (acc.1 ++ [x], acc.2 + v)
    | none => (acc.1, acc.2 + v)

/-- Total AVL tree visits performed during `Get-Coreset(k)` (summed over all `k + 1` iterations
and all `l` trees). -/
noncomputable def DynamicGonzalezState.getCoresetVisits {m l : ℕ} (st : DynamicGonzalezState m l)
    (k : ℕ) : ℕ :=
  (st.getCoresetVisitsAux (k + 1)).2

/-- Full coordinate-operation count for `Get-Coreset(k)` including line 1037's
`argmax_{v ∈ 𝒱} dist(x_v, Q)` (`O(k² m l)` coordinate ops alongside `O(k² l log q)` AVL visits). -/
noncomputable def DynamicGonzalezState.getCoresetFullOps {m l : ℕ} (st : DynamicGonzalezState m l)
    (k : ℕ) : ℕ :=
  st.getCoresetVisits k + (k + 1) * k * l * m

theorem DynamicGonzalezState.getCoresetFullOps_eq {m l : ℕ} (st : DynamicGonzalezState m l)
    (k : ℕ) :
    st.getCoresetFullOps k = st.getCoresetVisits k + (k + 1) * k * l * m := by rfl

private lemma nextCenter_spec {m l : ℕ} (hl : 1 ≤ l) {st : DynamicGonzalezState m l}
    (hinv : st.ValidInv) (hne : st.points.Nonempty) (Q : Finset (EuclideanSpace ℝ (Fin m))) :
    ∃ x, st.nextCenter Q = some x ∧ x ∈ st.points ∧
      (Q.Nonempty → ∀ r : Fin l,
        ∃ b, furthestQuery ProjectedPoint.proj (st.trees r)
              (Q.image fun c ↦ ⟪c, st.vectors r⟫) = some b ∧
            b.point ∈ st.points ∧
            metricDistToSet b.point Q ≤ metricDistToSet x Q ∧
            ∀ y ∈ st.points,
              dist1D ⟪y, st.vectors r⟫ (Q.image fun c ↦ ⟪c, st.vectors r⟫) ≤
                dist1D ⟪b.point, st.vectors r⟫ (Q.image fun c ↦ ⟪c, st.vectors r⟫)) := by
  classical
  have htree_spec : ∀ r : Fin l,
      ∃ b, furthestQuery ProjectedPoint.proj (st.trees r)
            (Q.image fun c ↦ ⟪c, st.vectors r⟫) = some b ∧
          b ∈ AVLTree.elements (st.trees r) ∧
          b.point ∈ st.points ∧
          b.proj = ⟪b.point, st.vectors r⟫ ∧
          ∀ y ∈ st.points,
            dist1D ⟪y, st.vectors r⟫ (Q.image fun c ↦ ⟪c, st.vectors r⟫) ≤
              dist1D ⟪b.point, st.vectors r⟫ (Q.image fun c ↦ ⟪c, st.vectors r⟫) := by
    intro r
    obtain ⟨hv, hel⟩ := hinv r
    have hel_ne : (AVLTree.elements (st.trees r)).Nonempty := by
      rw [hel]
      exact hne.image _
    obtain ⟨b, hq, hbm, hmax⟩ := furthestQuery_spec (monotone_projectedPoint_proj m) hv.ordered
      hel_ne (Q.image fun c ↦ ⟪c, st.vectors r⟫)
    have hbm' := hbm
    rw [hel] at hbm'
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.1 hbm'
    have hpt : b.point = p := by rw [← hpeq]
    have hprj : b.proj = ⟪b.point, st.vectors r⟫ := by rw [← hpeq]
    refine ⟨b, hq, hbm, hpt ▸ hp, hprj, fun y hy ↦ ?_⟩
    have hym : (⟨⟪y, st.vectors r⟫, y⟩ : ProjectedPoint m) ∈ AVLTree.elements (st.trees r) := by
      rw [hel]
      exact Finset.mem_image_of_mem _ hy
    have hle := hmax ⟨⟪y, st.vectors r⟫, y⟩ hym
    simpa only [hprj] using hle
  set cands : List (EuclideanSpace ℝ (Fin m)) :=
    (List.finRange l).filterMap fun r ↦
      let Qproj : Finset ℝ := Q.image fun c ↦ ⟪c, st.vectors r⟫
      (furthestQuery ProjectedPoint.proj (st.trees r) Qproj).map ProjectedPoint.point
  have hcands_sub : ∀ x ∈ cands, x ∈ st.points := by
    intro x hx
    simp only [cands, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at hx
    obtain ⟨r, b, hq, rfl⟩ := hx
    obtain ⟨b', hq', _, hb'pt, _, _⟩ := htree_spec r
    rw [hq] at hq'
    cases hq'
    exact hb'pt
  have hr0_mem : ∃ x, x ∈ cands := by
    let r0 : Fin l := ⟨0, by omega⟩
    obtain ⟨b, hq, _, _, _, _⟩ := htree_spec r0
    refine ⟨b.point, ?_⟩
    simp only [cands, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
    exact ⟨r0, b, hq, rfl⟩
  have hcands_ne : cands ≠ [] := by
    obtain ⟨x, hx⟩ := hr0_mem
    exact List.ne_nil_of_mem hx
  by_cases hQ : Q.Nonempty
  · obtain ⟨x, harg, hxm, hxmax⟩ := argmaxList_spec (fun y ↦ metricDistToSet y Q) cands hcands_ne
    refine ⟨x, ?_, hcands_sub x hxm, fun _ r ↦ ?_⟩
    · simp only [DynamicGonzalezState.nextCenter, hQ, ↓reduceIte]
      convert harg
    · obtain ⟨b, hq, _, hbpt, _, hmax⟩ := htree_spec r
      have hbc : b.point ∈ cands := by
        simp only [cands, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
        exact ⟨r, b, hq, rfl⟩
      exact ⟨b, hq, hbpt, hxmax b.point hbc, hmax⟩
  · cases hc : cands with
    | nil => exact absurd hc hcands_ne
    | cons x xs =>
      refine ⟨x, ?_, hcands_sub x (by rw [hc]; simp), fun hQ' ↦ absurd hQ' hQ⟩
      simp only [DynamicGonzalezState.nextCenter, hQ, ↓reduceIte]
      have hceq : ((List.finRange l).filterMap fun r ↦
          (furthestQuery ProjectedPoint.proj (st.trees r)
            (Q.image fun c ↦ ⟪c, st.vectors r⟫)).map ProjectedPoint.point) = x :: xs := by
        convert hc
      rw [hceq]
      rfl

/-- `Get-Coreset(k)` always returns a subset of `st.points` of cardinality at most `k + 1`. -/
theorem DynamicGonzalezState.getCoreset_subset_and_card {m l : ℕ} (hl : 1 ≤ l)
    {st : DynamicGonzalezState m l} (hinv : st.ValidInv) (k : ℕ) :
    st.getCoreset k ⊆ st.points ∧ (st.getCoreset k).card ≤ k + 1 := by
  have hstep_inv : ∀ n : ℕ,
      (∀ x ∈ st.getCoresetListAux n, x ∈ st.points) ∧ (st.getCoresetListAux n).length ≤ n := by
    intro n
    induction n with
    | zero => exact ⟨fun _ h ↦ by simp [getCoresetListAux] at h, le_rfl⟩
    | succ n ih =>
      obtain ⟨hsub, hlen⟩ := ih
      set L := st.getCoresetListAux n
      simp only [getCoresetListAux]
      by_cases hne : st.points.Nonempty
      · obtain ⟨x, hx_eq, hx_pt, _⟩ := nextCenter_spec hl hinv hne L.toFinset
        rw [hx_eq]
        refine ⟨fun y hy ↦ ?_, by simp; omega⟩
        rcases List.mem_append.1 hy with hyL | hyx
        · exact hsub y hyL
        · simp only [List.mem_singleton] at hyx
          exact hyx ▸ hx_pt
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hnone : st.nextCenter L.toFinset = none := by
          have hcands_empty :
              ((List.finRange l).filterMap fun r ↦
                (furthestQuery ProjectedPoint.proj (st.trees r)
                  (L.toFinset.image fun c ↦ ⟪c, st.vectors r⟫)).map
                    ProjectedPoint.point) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro r _
            have ht_nil : st.trees r = .nil := by
              have hel := (hinv r).2
              rw [hne, Finset.image_empty] at hel
              cases ht : st.trees r with
              | nil => rfl
              | node a ha1 hl1 hr1 =>
                have ha : a ∈ AVLTree.elements (st.trees r) := by
                  rw [ht]; exact AVLTree.mem_elements_node.2 (Or.inl rfl)
                rw [hel] at ha
                exact absurd ha (Finset.notMem_empty a)
            have hq_none : furthestQuery ProjectedPoint.proj (st.trees r)
                (L.toFinset.image fun c ↦ ⟪c, st.vectors r⟫) = none := by
              rw [ht_nil, furthestQuery_nil]
            simp [hq_none]
          unfold DynamicGonzalezState.nextCenter
          split_ifs
          · rw [← argmaxList_nil (fun x ↦ metricDistToSet x _)]
            exact congrArg (argmaxList (fun x ↦ metricDistToSet x _)) hcands_empty
          · exact (congrArg List.head? hcands_empty).trans rfl
        rw [hnone]
        dsimp only
        exact ⟨hsub, hlen.trans (Nat.le_succ n)⟩
  obtain ⟨hsub, hlen⟩ := hstep_inv (k + 1)
  refine ⟨fun x hx ↦ hsub x (List.mem_toFinset.1 hx), ?_⟩
  exact (List.toFinset_card_le _).trans hlen

/-- When `st.points` is nonempty, `st.getCoreset k` is nonempty. -/
theorem DynamicGonzalezState.getCoreset_nonempty {m l : ℕ} (hl : 1 ≤ l)
    {st : DynamicGonzalezState m l} (hinv : st.ValidInv) (hne : st.points.Nonempty) (k : ℕ) :
    (st.getCoreset k).Nonempty := by
  have hlen : (st.getCoresetListAux (k + 1)).length = k + 1 := by
    have haux : ∀ n : ℕ, (st.getCoresetListAux n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [getCoresetListAux]
        obtain ⟨x, hx_eq, _, _⟩ := nextCenter_spec hl hinv hne (st.getCoresetListAux n).toFinset
        rw [hx_eq, List.length_append, List.length_singleton, ih]
    exact haux (k + 1)
  have hpos : 0 < (st.getCoresetList k).length := by unfold getCoresetList; omega
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hpos
  exact ⟨y, List.mem_toFinset.2 hy⟩

/-- AVL tree visit bound for `Get-Coreset(k)`: at most `4 * (k + 1) * max 1 k * l * log₂(q + 1)`
(`O(k² l log q)`). -/
theorem DynamicGonzalezState.getCoresetVisits_le {m l : ℕ} {st : DynamicGonzalezState m l}
    (hinv : st.ValidInv) {q : ℕ} (hq : st.points.card ≤ q) (k : ℕ) :
    st.getCoresetVisits k ≤ 4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) := by
  have hstep_le : ∀ Q : Finset (EuclideanSpace ℝ (Fin m)), Q.card ≤ k →
      st.getCoresetStepVisits Q ≤ 4 * max 1 k * l * Nat.log 2 (q + 1) := by
    intro Q hQk
    have htree_le : ∀ r : Fin l,
        furthestQueryVisits ProjectedPoint.proj (st.trees r)
          (Q.image fun c ↦ ⟪c, st.vectors r⟫) ≤
          4 * max 1 k * Nat.log 2 (q + 1) := by
      intro r
      have h1 := furthestQueryVisits_le_log ProjectedPoint.proj (hinv r).1
        (Q.image fun c ↦ ⟪c, st.vectors r⟫)
      have hcard_Q : (Q.image fun c ↦ ⟪c, st.vectors r⟫).card ≤ k :=
        Finset.card_image_le.trans hQk
      have hcard_t : (AVLTree.elements (st.trees r)).card ≤ q := by
        rw [(hinv r).2]
        exact Finset.card_image_le.trans hq
      have hmax_le : max 1 (Q.image fun c ↦ ⟪c, st.vectors r⟫).card ≤ max 1 k :=
        max_le_max_left 1 hcard_Q
      have hlog_le : Nat.log 2 ((AVLTree.elements (st.trees r)).card + 1) ≤ Nat.log 2 (q + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hcard_t 1)
      exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hmax_le) hlog_le)
    unfold getCoresetStepVisits
    calc ∑ r : Fin l, furthestQueryVisits ProjectedPoint.proj (st.trees r)
            (Q.image fun c ↦ ⟪c, st.vectors r⟫)
        ≤ ∑ _r : Fin l, 4 * max 1 k * Nat.log 2 (q + 1) :=
          Finset.sum_le_sum fun r _ ↦ htree_le r
      _ = 4 * max 1 k * l * Nat.log 2 (q + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hrec : ∀ n : ℕ, n ≤ k + 1 →
      (st.getCoresetVisitsAux n).1.length ≤ n ∧
        (st.getCoresetVisitsAux n).2 ≤ n * (4 * max 1 k * l * Nat.log 2 (q + 1)) := by
    intro n hn
    induction n with
    | zero => exact ⟨le_rfl, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨hlen, hvis⟩ := ih (by omega)
      set acc := st.getCoresetVisitsAux n
      have hcard_acc : acc.1.toFinset.card ≤ k :=
        (List.toFinset_card_le _).trans (by omega)
      have hv := hstep_le acc.1.toFinset hcard_acc
      simp only [getCoresetVisitsAux]
      cases st.nextCenter acc.1.toFinset with
      | none =>
        dsimp only
        refine ⟨hlen.trans (Nat.le_succ n), ?_⟩
        calc acc.2 + st.getCoresetStepVisits acc.1.toFinset
            ≤ n * (4 * max 1 k * l * Nat.log 2 (q + 1)) +
                4 * max 1 k * l * Nat.log 2 (q + 1) := Nat.add_le_add hvis hv
          _ = (n + 1) * (4 * max 1 k * l * Nat.log 2 (q + 1)) := by ring
      | some x =>
        dsimp only
        refine ⟨by simp; omega, ?_⟩
        calc acc.2 + st.getCoresetStepVisits acc.1.toFinset
            ≤ n * (4 * max 1 k * l * Nat.log 2 (q + 1)) +
                4 * max 1 k * l * Nat.log 2 (q + 1) := Nat.add_le_add hvis hv
          _ = (n + 1) * (4 * max 1 k * l * Nat.log 2 (q + 1)) := by ring
  have hfinal := (hrec (k + 1) le_rfl).2
  have heq : (k + 1) * (4 * max 1 k * l * Nat.log 2 (q + 1)) =
      4 * (k + 1) * max 1 k * l * Nat.log 2 (q + 1) := by ring
  rw [heq] at hfinal
  exact hfinal

/-- Deterministic coreset guarantee for Algorithm 5: whenever `GoodProjectionCollection A k L V`
holds on the fixed universe `A ⊇ st.points`, `st.getCoreset k` is a `(1 + 8 * k * L)`-coreset for
`k`-Center on `st.points` (`main.tex:1056-1074`). -/
theorem dynamicGonzalez_getCoreset_isCoreset {m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {L : ℝ} (hL : 0 < L)
    {A : Finset (EuclideanSpace ℝ (Fin m))} {st : DynamicGonzalezState m l}
    (hinv : st.ValidInv) (hsub : st.points ⊆ A)
    (hgood : GoodProjectionCollection A k L st.vectors) :
    IsMetricKCenterCoreset k (1 + 8 * (k : ℝ) * L) st.points (st.getCoreset k) := by
  by_cases hne : st.points.Nonempty
  · let g : ℕ → List (EuclideanSpace ℝ (Fin m)) := st.getCoresetListAux
    have hg_len : ∀ n : ℕ, (g n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [g, DynamicGonzalezState.getCoresetListAux]
        obtain ⟨x, hx_eq, _, _⟩ := nextCenter_spec hl hinv hne (g n).toFinset
        rw [hx_eq, List.length_append, List.length_singleton, ih]
    have hg_pref : ∀ n r : ℕ, n ≤ r → g n <+: g r := by
      intro n r hnr
      induction r with
      | zero =>
        have : n = 0 := by omega
        subst this
        exact List.prefix_refl _
      | succ r ih =>
        rcases eq_or_lt_of_le hnr with rfl | hlt
        · exact List.prefix_refl _
        · refine (ih (by omega)).trans ?_
          simp only [g, DynamicGonzalezState.getCoresetListAux]
          obtain ⟨x, hx_eq, _, _⟩ := nextCenter_spec hl hinv hne (g r).toFinset
          rw [hx_eq]
          exact List.prefix_append _ _
    let b : Fin (k + 1) → EuclideanSpace ℝ (Fin m) :=
      fun i ↦ (g (k + 1))[i.1]'(by rw [hg_len]; exact i.2)
    have hget_pref : ∀ n (hn : n ≤ k + 1) (idx : ℕ) (hidx : idx < n),
        (g n)[idx]'(by rw [hg_len]; exact hidx) = b ⟨idx, by omega⟩ := fun n hn idx hidx ↦
      List.IsPrefix.getElem (hg_pref n (k + 1) hn) (by rw [hg_len]; exact hidx)
    have hrange_eq : gonzalezRange b = st.getCoreset k := by
      ext x
      have hmem_core : x ∈ st.getCoreset k ↔ x ∈ g (k + 1) := by
        unfold DynamicGonzalezState.getCoreset DynamicGonzalezState.getCoresetList
        exact List.mem_toFinset
      rw [mem_gonzalezRange, hmem_core, List.mem_iff_getElem]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, by rw [hg_len]; exact i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by rw [hg_len] at hi; exact hi⟩, rfl⟩
    -- Prove `b` is a `(4 * k * L)`-approximate Gonzalez sequence on `st.points`.
    have happrox : IsApproxGonzalezSeq (4 * (k : ℝ) * L) st.points b := by
      rw [isApproxGonzalezSeq_iff]
      refine ⟨?_, ?_⟩
      · intro i
        have hmem : b i ∈ st.getCoreset k := hrange_eq ▸ mem_gonzalezRange.2 ⟨i, rfl⟩
        exact (st.getCoreset_subset_and_card hl hinv k).1 hmem
      · intro s a ha
        have hgs_eq : (g (s.1 + 1)).toFinset = gonzalezPrefix b s := by
          ext x
          rw [List.mem_toFinset, List.mem_iff_getElem]
          constructor
          · rintro ⟨idx, hidx, rfl⟩
            have hlt : idx < s.1 + 1 := by rw [hg_len] at hidx; exact hidx
            rw [hget_pref (s.1 + 1) (by omega) idx hlt]
            exact mem_gonzalezPrefix (r := ⟨idx, by omega⟩) (Nat.le_of_lt_succ hlt)
          · intro hx
            obtain ⟨r, hrle, rfl⟩ := mem_gonzalezPrefix_iff.1 hx
            exact ⟨r.1, by rw [hg_len]; omega, hget_pref (s.1 + 1) (by omega) r.1 (by omega)⟩
        set Q := gonzalezPrefix b s
        have hQne : Q.Nonempty := gonzalezPrefix_nonempty b s
        have hQsubA : Q ⊆ A := by
          intro c hc
          obtain ⟨r, _, rfl⟩ := mem_gonzalezPrefix_iff.1 hc
          have hm : b r ∈ st.getCoreset k := hrange_eq ▸ mem_gonzalezRange.2 ⟨r, rfl⟩
          exact hsub ((st.getCoreset_subset_and_card hl hinv k).1 hm)
        have hQcard : Q.card ≤ k := by
          rw [← hgs_eq]
          exact (List.toFinset_card_le _).trans (by rw [hg_len]; omega)
        obtain ⟨xnext, hxnext_eq, _, hxnext_spec⟩ := nextCenter_spec hl hinv hne Q
        have hbsucc_eq : b s.succ = xnext := by
          have hstep_g : g (s.1 + 2) = g (s.1 + 1) ++ [xnext] := by
            have hx_eq' : st.nextCenter (g (s.1 + 1)).toFinset = some xnext := by
              rw [hgs_eq]
              exact hxnext_eq
            change (match st.nextCenter (g (s.1 + 1)).toFinset with
              | some x => g (s.1 + 1) ++ [x]
              | none => g (s.1 + 1)) = g (s.1 + 1) ++ [xnext]
            rw [hx_eq']
          have hidx_eq := hget_pref (s.1 + 2) (by omega) (s.1 + 1) (by omega)
          have hget_last :
              (g (s.1 + 2))[s.1 + 1]'(by rw [hg_len]; omega) = xnext := by
            have hlen_le : (g (s.1 + 1)).length ≤ s.1 + 1 := by rw [hg_len]
            simp only [hstep_g, List.getElem_append_right hlen_le,
              hg_len, Nat.sub_self, List.getElem_singleton]
          exact hidx_eq.symm.trans hget_last
        obtain ⟨r, hr_lb, hr_ub⟩ :=
          (goodProjectionCollection_iff.1 hgood) Q hQsubA hQcard a (hsub ha)
        obtain ⟨cand, _, hcand_pt, hcand_le_next, hcand_max⟩ := hxnext_spec hQne r
        set v := st.vectors r
        set Qproj := Q.image fun c ↦ ⟪c, v⟫
        have hQproj_ne : Qproj.Nonempty := hQne.image _
        have hstep1 : (1 / (4 * (k : ℝ))) * metricDistToSet a Q ≤ dist1D ⟪a, v⟫ Qproj := by
          rw [le_dist1D_iff hQproj_ne]
          intro cproj hcproj
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hcproj
          calc (1 / (4 * (k : ℝ))) * metricDistToSet a Q
              ≤ (1 / (4 * (k : ℝ))) * dist a c :=
                mul_le_mul_of_nonneg_left (metricDistToSet_le_dist hc) (by positivity)
            _ = (1 / (4 * (k : ℝ))) * ‖c - a‖ := by
                rw [dist_comm, dist_eq_norm]
            _ ≤ |⟪a, v⟫ - ⟪c, v⟫| := hr_lb c hc
        have hstep2 : dist1D ⟪a, v⟫ Qproj ≤ dist1D ⟪cand.point, v⟫ Qproj := hcand_max a ha
        have hstep3 : dist1D ⟪cand.point, v⟫ Qproj ≤ L * metricDistToSet cand.point Q := by
          obtain ⟨c, hc, hmin⟩ := exists_dist_eq_metricDistToSet cand.point hQne
          calc dist1D ⟪cand.point, v⟫ Qproj
              ≤ |⟪cand.point, v⟫ - ⟪c, v⟫| := dist1D_le_abs_sub (Finset.mem_image_of_mem _ hc)
            _ ≤ L * ‖cand.point - c‖ := hr_ub cand.point (hsub hcand_pt) c (hQsubA hc)
            _ = L * metricDistToSet cand.point Q := by rw [← dist_eq_norm, hmin]
        have hkpos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
        have hchain : (1 / (4 * (k : ℝ))) * metricDistToSet a Q ≤
            L * metricDistToSet (b s.succ) Q := by
          rw [hbsucc_eq]
          exact (hstep1.trans hstep2).trans
            (hstep3.trans (mul_le_mul_of_nonneg_left hcand_le_next hL.le))
        calc metricDistToSet a Q
            = (4 * (k : ℝ)) * ((1 / (4 * (k : ℝ))) * metricDistToSet a Q) := by field_simp
          _ ≤ (4 * (k : ℝ)) * (L * metricDistToSet (b s.succ) Q) :=
              mul_le_mul_of_nonneg_left hchain hkpos.le
          _ = 4 * (k : ℝ) * L * metricDistToSet (b s.succ) Q := by ring
    have hcore := (approx_gonzalez_coreset hk (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ) * L) happrox).1
    rw [hrange_eq] at hcore
    have hconst : 1 + 2 * (4 * (k : ℝ) * L) = 1 + 8 * (k : ℝ) * L := by ring
    rwa [hconst] at hcore
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [isMetricKCenterCoreset_iff]
    refine ⟨(st.getCoreset_subset_and_card hl hinv k).1, fun C _ ↦ ?_⟩
    rw [hne, metricMaxDistToSet_empty]
    exact mul_nonneg (by positivity) (metricMaxDistToSet_nonneg _ _)

/-- **Lemma 3.13 (`\label{lemma:dynamicI_full}`, Dynamic Gonzalez Guarantee)**:
For any fixed universe `A ⊆ ℝ^m` with `|A| ≤ q`, `k ≥ 1`, `0 < δ`, and
`l ≥ max 1 (projectionVectorCount A.card k δ) = O(k log q + log(1/δ))`, sampling `l` independent
standard Gaussian vectors `V : Fin l → ℝ^m` guarantees with failure probability at most `δ` that
for **every** adaptive sequence of insertions/deletions drawing inserted points from `A`,
Algorithm 5 maintains an `(1 + 16 √2 · k · √(log (max 1 q)))`-coreset for `k`-Center on the
current active set `P` of size `≤ k + 1`, with AVL visit count `≤ 2 l log₂(q + 1)` per update and
`≤ 4 (k + 1) k l log₂(q + 1)` per `Get-Coreset` call (plus `l m` inner-product ops per update and
`≤ (k + 1) k l m` coordinate ops in `argmax dist(x_v, Q)`). -/
theorem lemma_dynamic_gonzalez {m k l q : ℕ} (hk : 1 ≤ k) (hl1 : 1 ≤ l)
    {A : Finset (EuclideanSpace ℝ (Fin m))} (hAq : A.card ≤ q)
    {δ : ℝ} (hδ : 0 < δ) (hl : projectionVectorCount A.card k δ ≤ l) :
    (Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin m)))
      {V | ¬ ∀ ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m))),
        (∀ op ∈ ops, op.1 = true → op.2 ∈ A) →
          let st := (DynamicGonzalezState.init V).applyUpdates ops
          (st.getCoreset k).card ≤ k + 1 ∧
          IsMetricKCenterCoreset k
            (1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ)))
            st.points (st.getCoreset k)} ≤ ENNReal.ofReal δ := by
  set L : ℝ := 2 * Real.sqrt (2 * Real.log A.card)
  set Lq : ℝ := 2 * Real.sqrt (2 * Real.log (max 1 q : ℕ))
  have hlog_le : Real.log A.card ≤ Real.log (max 1 q : ℕ) := by
    by_cases hA0 : A.card = 0
    · rw [hA0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast le_max_left 1 q)
    · exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hA0))
        (by exact_mod_cast hAq.trans (le_max_right 1 q))
  have hL_le_Lq : L ≤ Lq := by
    dsimp only [L, Lq]
    gcongr
  have hconst_eq :
      1 + 8 * (k : ℝ) * Lq =
        1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ)) := by
    dsimp only [Lq]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsub_bad :
      {V : Fin l → EuclideanSpace ℝ (Fin m) |
        ¬ ∀ ops : List (DynamicUpdateOp (EuclideanSpace ℝ (Fin m))),
          (∀ op ∈ ops, op.1 = true → op.2 ∈ A) →
            let st := (DynamicGonzalezState.init V).applyUpdates ops
            (st.getCoreset k).card ≤ k + 1 ∧
            IsMetricKCenterCoreset k
              (1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ)))
              st.points (st.getCoreset k)} ⊆
      {V : Fin l → EuclideanSpace ℝ (Fin m) | ¬ GoodProjectionCollection A k L V} := by
    intro V hfail hgood
    apply hfail
    intro ops hops
    set st := (DynamicGonzalezState.init V).applyUpdates ops
    have hinv : st.ValidInv :=
      DynamicGonzalezState.validInv_applyUpdates (DynamicGonzalezState.validInv_init V) ops
    have hvec : st.vectors = V := DynamicGonzalezState.vectors_applyUpdates _ ops
    have hsubA : st.points ⊆ A :=
      DynamicGonzalezState.points_subset_of_applyUpdates (Finset.empty_subset A) ops hops
    have hcard := (st.getCoreset_subset_and_card hl1 hinv k).2
    refine ⟨hcard, ?_⟩
    by_cases hLpos : 0 < L
    · have hgood' : GoodProjectionCollection A k L st.vectors := hvec ▸ hgood
      have hcore := dynamicGonzalez_getCoreset_isCoreset hk hl1 hLpos hinv hsubA hgood'
      rw [isMetricKCenterCoreset_iff] at hcore ⊢
      refine ⟨hcore.1, fun C hC ↦ (hcore.2 C hC).trans ?_⟩
      rw [← hconst_eq]
      exact mul_le_mul_of_nonneg_right (by gcongr) (metricMaxDistToSet_nonneg _ _)
    · have hA1 : A.card ≤ 1 := by
        by_contra hA2
        push Not at hA2
        have hlogp : 0 < Real.log A.card := Real.log_pos (by exact_mod_cast hA2)
        have hLp : 0 < L := by dsimp only [L]; positivity
        exact hLpos hLp
      have hP1 : st.points.card ≤ 1 := (Finset.card_le_card hsubA).trans hA1
      rw [isMetricKCenterCoreset_iff]
      refine ⟨(st.getCoreset_subset_and_card hl1 hinv k).1, fun C _ ↦ ?_⟩
      by_cases hPne : st.points.Nonempty
      · obtain ⟨x, hx⟩ := hPne
        have hPeq : st.points = {x} := Finset.card_le_one.1 hP1 |> fun hall ↦ by
          ext y
          simp only [Finset.mem_singleton]
          exact ⟨fun hy ↦ hall y hy x hx, fun hy ↦ hy ▸ hx⟩
        have hQne : (st.getCoreset k).Nonempty := st.getCoreset_nonempty hl1 hinv ⟨x, hx⟩ k
        have hQeq : st.getCoreset k = st.points := by
          apply Finset.eq_of_subset_of_card_le (st.getCoreset_subset_and_card hl1 hinv k).1
          rw [hPeq, Finset.card_singleton]
          exact Finset.card_pos.2 hQne
        rw [hQeq]
        have hge1 : (1 : ℝ) ≤
            1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ)) := by
          have : 0 ≤ 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 q : ℕ)) := by
            positivity
          linarith
        exact le_mul_of_one_le_left (metricMaxDistToSet_nonneg _ _) hge1
      · rw [Finset.not_nonempty_iff_eq_empty] at hPne
        rw [hPne, metricMaxDistToSet_empty]
        exact mul_nonneg (by positivity) (metricMaxDistToSet_nonneg _ _)
  exact (measure_mono hsub_bad).trans (random_projection_guarantee hk A hδ hl)

end Papers.arxiv_2106_16112
