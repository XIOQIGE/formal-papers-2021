module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cube Complex Construction for Three-Dimensional Grid Graphs

Formalizes the cube complex `U`, `T(n)`, `C(α)`, `W(α)`, `S(α) = ∂W(α)`, boundary complex `𝒯_S`,
and grid skeleton `Y(α)` in `EuclideanSpace ℝ (Fin 3)`, proving `cubeUnionWOneSkeleton α ⊆
surfaceS α`, `surfaceBoundaryOneSkeleton α = cubeUnionWOneSkeleton α`, realization of
`Combinatorics.Grid.gridGraph α` in `gridSkeletonY α`, `gridSkeletonY α = cubeUnionWOneSkeleton α`
for odd parameters, and strict inclusion for `(2, 2, 2)`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section Helpers

private lemma exists_two_ne_of_two_le_card {p : Fin 3 → Prop} [DecidablePred p]
    (h : 2 ≤ (Finset.univ.filter p).card) : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ p i₁ ∧ p i₂ := by
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter p).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  exact ⟨i₁, i₂, hne, hi₁, hi₂⟩

private lemma two_le_card_of_two_ne {p : Fin 3 → Prop} [DecidablePred p] {i₁ i₂ : Fin 3}
    (hne : i₁ ≠ i₂) (h₁ : p i₁) (h₂ : p i₂) : 2 ≤ (Finset.univ.filter p).card :=
  (Finset.card_pair hne) ▸ Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj ⊢; rcases hj with rfl | rfl <;> assumption

private lemma card_filter_lt_two_of_two_not {p : Fin 3 → Prop} [DecidablePred p] {i₁ i₂ : Fin 3}
    (hne : i₁ ≠ i₂) (h₁ : ¬ p i₁) (h₂ : ¬ p i₂) : (Finset.univ.filter p).card < 2 := by
  by_contra hge; push Not at hge
  obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := exists_two_ne_of_two_le_card hge
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all

private def thirdFin3 (i₁ i₂ : Fin 3) : Fin 3 :=
  if i₁ ≠ 0 ∧ i₂ ≠ 0 then 0 else if i₁ ≠ 1 ∧ i₂ ≠ 1 then 1 else 2

private lemma thirdFin3_ne_left {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) : thirdFin3 i₁ i₂ ≠ i₁ := by
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [thirdFin3]

private lemma thirdFin3_ne_right {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) : thirdFin3 i₁ i₂ ≠ i₂ := by
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [thirdFin3]

private lemma fin3_eq_or_eq_or_third {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) (j : Fin 3) :
    j = i₁ ∨ j = i₂ ∨ j = thirdFin3 i₁ i₂ := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all [thirdFin3]

private lemma eq_of_nat_cast_le_of_lt_succ {a b : ℕ} {r : ℝ} (h1 : (a : ℝ) < r)
    (h2 : r < (a : ℝ) + 1) (h3 : (b : ℝ) ≤ r) (h4 : r ≤ (b : ℝ) + 1) : b = a := by
  have hlt1 : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; exact lt_of_le_of_lt h3 h2
  have hlt2 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; exact lt_of_lt_of_le h1 h4
  rw [Nat.cast_lt] at hlt1 hlt2; omega

private lemma coord_eq_of_mem_Icc_add {k a : ℕ} {r δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr : r = (a : ℝ) + δ) (hk : (k : ℝ) ≤ r ∧ r ≤ (k : ℝ) + 1) : k = a :=
  eq_of_nat_cast_le_of_lt_succ (a := a) (hr ▸ by linarith) (hr ▸ by linarith) hk.1 hk.2

private lemma coord_eq_of_mem_Icc_sub {k a : ℕ} {r δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hr : r = (a : ℝ) + -δ) (hk : (k : ℝ) ≤ r ∧ r ≤ (k : ℝ) + 1) : 1 ≤ a ∧ k = a - 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [Nat.cast_zero, zero_add] at hr; linarith [Nat.cast_nonneg (α := ℝ) k]
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    refine ⟨ha1, eq_of_nat_cast_le_of_lt_succ (a := a - 1) ?_ ?_ hk.1 hk.2⟩ <;>
      · rw [hr, Nat.cast_sub ha1, Nat.cast_one]; linarith

private lemma nat_cast_of_int_mem_Icc {r : ℝ} {M : ℕ} (hr0 : 0 ≤ r) (hrM : r ≤ (M : ℝ))
    (hm : ∃ m : ℤ, r = (m : ℝ)) : ∃ a : ℕ, a ≤ M ∧ r = (a : ℝ) := by
  obtain ⟨m, rfl⟩ := hm; have hEq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by exact_mod_cast hr0)
  exact ⟨m.toNat, by exact_mod_cast (by simpa [hEq] using hrM : ((m.toNat : ℤ) : ℝ) ≤ M),
    by exact_mod_cast hEq.symm⟩

private lemma mem_ball_of_coord_dist_sq_le {x y : EuclideanSpace ℝ (Fin 3)} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ_eps : δ ≤ ε / 4)
    (hbd : ∀ j : Fin 3, dist (y j) (x j) ^ 2 ≤ δ ^ 2) : y ∈ Metric.ball x ε := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε]
  have h3 := (Finset.sum_le_sum fun j _ ↦ hbd j).trans_eq (by simp : ∑ _ : Fin 3, δ ^ 2 = 3 * δ ^ 2)
  nlinarith [show δ ^ 2 ≤ (ε / 4) ^ 2 by nlinarith]

private lemma exists_parity_coord {M a : ℕ} (ha1 : 1 ≤ a) (haM : a < M) (p : ℕ)
    {r : ℝ} (hr : r = (a : ℝ)) : ∃ k < M, k % 2 = p % 2 ∧ (r = (k : ℝ) ∨ r = (k : ℝ) + 1) := by
  refine ⟨if a % 2 = p % 2 then a else a - 1, by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
  rw [hr]; split_ifs
  · exact Or.inl rfl
  · right; rw [Nat.cast_sub ha1, Nat.cast_one]; ring

end Helpers

section UnitCubeAndUnion

/-- The closed unit cube `[0, 1]^3` in `EuclideanSpace ℝ (Fin 3)`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}
/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def :
    unitCube = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1} := by rfl
/-- Membership characterization of `unitCube`. -/
@[simp, grind =] theorem mem_unitCube_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitCube ↔ ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The unit cube translated by `n : Fin 3 → ℕ` in `EuclideanSpace ℝ (Fin 3)`. -/
def translatedCube (n : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, (n i : ℝ) ≤ x i ∧ x i ≤ (n i : ℝ) + 1}
/-- Definitional unfolding of `translatedCube`. -/
theorem translatedCube_def (n : Fin 3 → ℕ) : translatedCube n =
    {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, (n i : ℝ) ≤ x i ∧ x i ≤ (n i : ℝ) + 1} := by rfl
/-- Membership characterization of `translatedCube`. -/
@[simp, grind =] theorem mem_translatedCube_iff (n : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ translatedCube n ↔ ∀ i : Fin 3, (n i : ℝ) ≤ x i ∧ x i ≤ (n i : ℝ) + 1 := Iff.rfl
/-- The zero translation `translatedCube 0` coincides with `unitCube`. -/
@[simp, grind =] theorem translatedCube_zero : translatedCube 0 = unitCube := by
  ext x; simp [mem_translatedCube_iff, mem_unitCube_iff]

/-- The index set `C(α)` of triples strictly below `α` with at least two even coordinates. -/
def allOddCubeIndexSet (α : Fin 3 → ℕ) : Set (Fin 3 → ℕ) :=
  {n | 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ n i % 2 = 0).card ∧ ∀ i : Fin 3, n i < α i}
/-- Definitional unfolding of `allOddCubeIndexSet`. -/
theorem allOddCubeIndexSet_def (α : Fin 3 → ℕ) : allOddCubeIndexSet α =
    {n : Fin 3 → ℕ | 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ n i % 2 = 0).card ∧
      ∀ i : Fin 3, n i < α i} := by rfl
/-- Membership characterization of `allOddCubeIndexSet`. -/
@[simp, grind =] theorem mem_allOddCubeIndexSet_iff (α n : Fin 3 → ℕ) : n ∈ allOddCubeIndexSet α ↔
    2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ n i % 2 = 0).card ∧ ∀ i : Fin 3, n i < α i := Iff.rfl
/-- The index set `allOddCubeIndexSet α` is finite. -/
theorem finite_allOddCubeIndexSet (α : Fin 3 → ℕ) : (allOddCubeIndexSet α).Finite :=
  (Set.Finite.pi fun i : Fin 3 ↦ Set.finite_lt_nat (α i)).subset fun _ hn i _ ↦ hn.2 i

/-- The solid cube union `W(α) = ⋃ n ∈ C(α), T(n)` in `EuclideanSpace ℝ (Fin 3)`. -/
def cubeUnionW (α : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ n ∈ allOddCubeIndexSet α, translatedCube n
/-- Definitional unfolding of `cubeUnionW`. -/
theorem cubeUnionW_def (α : Fin 3 → ℕ) :
    cubeUnionW α = ⋃ n ∈ allOddCubeIndexSet α, translatedCube n := by rfl
/-- Membership characterization of `cubeUnionW`. -/
theorem mem_cubeUnionW_iff (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ cubeUnionW α ↔ ∃ n ∈ allOddCubeIndexSet α, x ∈ translatedCube n := by
  simp only [cubeUnionW_def, Set.mem_iUnion, exists_prop]

/-- The topological boundary surface `S(α) = ∂W(α)`. -/
def surfaceS (α : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) := frontier (cubeUnionW α)
/-- Definitional unfolding of `surfaceS`. -/
theorem surfaceS_def (α : Fin 3 → ℕ) : surfaceS α = frontier (cubeUnionW α) := by rfl

/-- Every translated cube `translatedCube n` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_translatedCube (n : Fin 3 → ℕ) : IsClosed (translatedCube n) := by
  rw [show translatedCube n = ⋂ i : Fin 3,
      {x : EuclideanSpace ℝ (Fin 3) | (n i : ℝ) ≤ x i ∧ x i ≤ (n i : ℝ) + 1} from by ext; simp]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

/-- The finite union `cubeUnionW α` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_cubeUnionW (α : Fin 3 → ℕ) : IsClosed (cubeUnionW α) := by
  rw [cubeUnionW_def]
  exact (finite_allOddCubeIndexSet α).isClosed_biUnion fun n _ ↦ isClosed_translatedCube n

/-- Since `cubeUnionW α` is closed, `surfaceS α` equals `cubeUnionW α \ interior (cubeUnionW α)`. -/
theorem surfaceS_eq_diff_interior (α : Fin 3 → ℕ) :
    surfaceS α = cubeUnionW α \ interior (cubeUnionW α) := by
  rw [surfaceS_def, (isClosed_cubeUnionW α).frontier_eq]

/-- The boundary surface `surfaceS α` is contained in `cubeUnionW α`. -/
theorem surfaceS_subset_cubeUnionW (α : Fin 3 → ℕ) : surfaceS α ⊆ cubeUnionW α := by
  rw [surfaceS_def]; exact (isClosed_cubeUnionW α).frontier_subset

/-- For positive grid parameters, the origin belongs to `cubeUnionW α`. -/
theorem origin_mem_cubeUnionW {α : Fin 3 → ℕ} (hα : IsPositiveGridParam α) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ cubeUnionW α := by
  refine (mem_cubeUnionW_iff α 0).mpr ⟨0, ⟨?_, fun i ↦ hα.pos i⟩, fun i ↦ by simp⟩
  rw [show (Finset.univ.filter fun i : Fin 3 ↦ (0 : Fin 3 → ℕ) i % 2 = 0) = Finset.univ
    from by ext; simp]; decide

/-- For positive grid parameters, the origin lies on `surfaceS α`. -/
theorem origin_mem_surfaceS {α : Fin 3 → ℕ} (hα : IsPositiveGridParam α) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ surfaceS α := by
  rw [surfaceS_eq_diff_interior]; refine ⟨origin_mem_cubeUnionW hα, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(ε / 2), 0, 0]
  have hyball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ε := by
    rw [Metric.mem_ball, dist_zero_right]; refine (sq_lt_sq₀ (norm_nonneg y) hε.le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [y]; nlinarith
  obtain ⟨n, _, hyn⟩ := (mem_cubeUnionW_iff α y).mp (hball hyball)
  have hy0 : (n 0 : ℝ) ≤ -(ε / 2) := (hyn 0).1
  linarith [Nat.cast_nonneg (α := ℝ) (n 0)]

end UnitCubeAndUnion

section CubeOneSkeleton

/-- The 1-skeleton of `unitCube`: points of `unitCube` with at least two `{0, 1}` coordinates. -/
def unitCubeOneSkeleton : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ unitCube ∧ 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ x i = 0 ∨ x i = 1).card}
/-- Definitional unfolding of `unitCubeOneSkeleton`. -/
theorem unitCubeOneSkeleton_def : unitCubeOneSkeleton = {x : EuclideanSpace ℝ (Fin 3) |
    x ∈ unitCube ∧ 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ x i = 0 ∨ x i = 1).card} := by rfl
/-- Membership characterization of `unitCubeOneSkeleton`. -/
@[simp, grind =] theorem mem_unitCubeOneSkeleton_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitCubeOneSkeleton ↔
      x ∈ unitCube ∧ 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ x i = 0 ∨ x i = 1).card := Iff.rfl

/-- The 1-skeleton of `translatedCube n`. -/
def translatedCubeOneSkeleton (n : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ translatedCube n ∧
    2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ x i = (n i : ℝ) ∨ x i = (n i : ℝ) + 1).card}
/-- Definitional unfolding of `translatedCubeOneSkeleton`. -/
theorem translatedCubeOneSkeleton_def (n : Fin 3 → ℕ) : translatedCubeOneSkeleton n =
    {x : EuclideanSpace ℝ (Fin 3) | x ∈ translatedCube n ∧ 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦
      x i = (n i : ℝ) ∨ x i = (n i : ℝ) + 1).card} := by rfl
/-- Membership characterization of `translatedCubeOneSkeleton`. -/
@[simp, grind =] theorem mem_translatedCubeOneSkeleton_iff (n : Fin 3 → ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : x ∈ translatedCubeOneSkeleton n ↔ x ∈ translatedCube n ∧ 2 ≤
      (Finset.univ.filter fun i : Fin 3 ↦ x i = (n i : ℝ) ∨ x i = (n i : ℝ) + 1).card := Iff.rfl
/-- The zero translation `translatedCubeOneSkeleton 0` coincides with `unitCubeOneSkeleton`. -/
@[simp, grind =] theorem translatedCubeOneSkeleton_zero :
    translatedCubeOneSkeleton 0 = unitCubeOneSkeleton := by
  ext x; simp [mem_translatedCubeOneSkeleton_iff, mem_unitCubeOneSkeleton_iff]

/-- Union of the 1-skeletons of all cubes `translatedCube n` for `n ∈ allOddCubeIndexSet α`. -/
def cubeUnionWOneSkeleton (α : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ n ∈ allOddCubeIndexSet α, translatedCubeOneSkeleton n
/-- Definitional unfolding of `cubeUnionWOneSkeleton`. -/
theorem cubeUnionWOneSkeleton_def (α : Fin 3 → ℕ) :
    cubeUnionWOneSkeleton α = ⋃ n ∈ allOddCubeIndexSet α, translatedCubeOneSkeleton n := by rfl
/-- Membership characterization of `cubeUnionWOneSkeleton`. -/
theorem mem_cubeUnionWOneSkeleton_iff (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ cubeUnionWOneSkeleton α ↔ ∃ n ∈ allOddCubeIndexSet α, x ∈ translatedCubeOneSkeleton n := by
  simp only [cubeUnionWOneSkeleton_def, Set.mem_iUnion, exists_prop]
/-- `cubeUnionWOneSkeleton α` is contained in `cubeUnionW α`. -/
theorem cubeUnionWOneSkeleton_subset_cubeUnionW (α : Fin 3 → ℕ) :
    cubeUnionWOneSkeleton α ⊆ cubeUnionW α := fun _ hx ↦ by
  obtain ⟨n, hn, hxsk⟩ := (mem_cubeUnionWOneSkeleton_iff α _).mp hx
  exact (mem_cubeUnionW_iff α _).mpr ⟨n, hn, hxsk.1⟩

/-- Square 2-cell face of `translatedCube n` normal to axis `i` on side `b : Bool`. -/
def cubeSquareFace (n : Fin 3 → ℕ) (i : Fin 3) (b : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ translatedCube n ∧ x i = (n i : ℝ) + if b then 1 else 0}
/-- Definitional unfolding of `cubeSquareFace`. -/
theorem cubeSquareFace_def (n : Fin 3 → ℕ) (i : Fin 3) (b : Bool) : cubeSquareFace n i b =
    {x : EuclideanSpace ℝ (Fin 3) |
      x ∈ translatedCube n ∧ x i = (n i : ℝ) + if b then 1 else 0} := by rfl
/-- Membership characterization of `cubeSquareFace`. -/
@[simp, grind =] theorem mem_cubeSquareFace_iff (n : Fin 3 → ℕ) (i : Fin 3) (b : Bool)
    (x : EuclideanSpace ℝ (Fin 3)) : x ∈ cubeSquareFace n i b ↔
      x ∈ translatedCube n ∧ x i = (n i : ℝ) + if b then 1 else 0 := Iff.rfl

/-- The 1-skeleton (0- and 1-cells) of the boundary square `cubeSquareFace n i b`. -/
def cubeSquareFaceOneSkeleton (n : Fin 3 → ℕ) (i : Fin 3) (b : Bool) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ cubeSquareFace n i b ∧
    ∃ j : Fin 3, j ≠ i ∧ (x j = (n j : ℝ) ∨ x j = (n j : ℝ) + 1)}
/-- Definitional unfolding of `cubeSquareFaceOneSkeleton`. -/
theorem cubeSquareFaceOneSkeleton_def (n : Fin 3 → ℕ) (i : Fin 3) (b : Bool) :
    cubeSquareFaceOneSkeleton n i b = {x : EuclideanSpace ℝ (Fin 3) | x ∈ cubeSquareFace n i b ∧
      ∃ j : Fin 3, j ≠ i ∧ (x j = (n j : ℝ) ∨ x j = (n j : ℝ) + 1)} := by rfl

/-- `cubeSquareFaceOneSkeleton n i b` equals
`cubeSquareFace n i b ∩ translatedCubeOneSkeleton n`. -/
theorem cubeSquareFaceOneSkeleton_eq_inter (n : Fin 3 → ℕ) (i : Fin 3) (b : Bool) :
    cubeSquareFaceOneSkeleton n i b = cubeSquareFace n i b ∩ translatedCubeOneSkeleton n := by
  ext x; simp only [cubeSquareFaceOneSkeleton_def, Set.mem_ofPred_eq, Set.mem_inter_iff,
    mem_cubeSquareFace_iff, mem_translatedCubeOneSkeleton_iff]
  refine ⟨fun ⟨⟨hxT, hxi⟩, j, hjne, hxj⟩ ↦ ⟨⟨hxT, hxi⟩, hxT, two_le_card_of_two_ne hjne.symm
    (by cases b <;> simp_all) hxj⟩, fun ⟨⟨hxT, hxi⟩, _, hcard⟩ ↦ ⟨⟨hxT, hxi⟩, ?_⟩⟩
  obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := exists_two_ne_of_two_le_card hcard
  exact if h1 : j₁ = i then ⟨j₂, fun h ↦ hjne (h1.trans h.symm), hj₂⟩ else ⟨j₁, h1, hj₁⟩

/-- The 1-skeleton `skel(𝒯_S)` formed by the 0- and 1-cells of boundary square faces of cubes in
`allOddCubeIndexSet α` that lie inside `surfaceS α`. -/
def surfaceBoundaryOneSkeleton (α : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ n ∈ allOddCubeIndexSet α, ⋃ i : Fin 3, ⋃ b : Bool,
    ⋃ (_ : cubeSquareFace n i b ⊆ surfaceS α), cubeSquareFaceOneSkeleton n i b
/-- Definitional unfolding of `surfaceBoundaryOneSkeleton`. -/
theorem surfaceBoundaryOneSkeleton_def (α : Fin 3 → ℕ) : surfaceBoundaryOneSkeleton α =
    ⋃ n ∈ allOddCubeIndexSet α, ⋃ i : Fin 3, ⋃ b : Bool,
      ⋃ (_ : cubeSquareFace n i b ⊆ surfaceS α), cubeSquareFaceOneSkeleton n i b := by rfl
/-- Membership characterization of `surfaceBoundaryOneSkeleton`. -/
theorem mem_surfaceBoundaryOneSkeleton_iff (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ surfaceBoundaryOneSkeleton α ↔ ∃ n ∈ allOddCubeIndexSet α, ∃ i : Fin 3, ∃ b : Bool,
      cubeSquareFace n i b ⊆ surfaceS α ∧ x ∈ cubeSquareFaceOneSkeleton n i b := by
  simp only [surfaceBoundaryOneSkeleton_def, Set.mem_iUnion, exists_prop]

/-- Every point of `cubeUnionWOneSkeleton α` lies on the topological boundary `surfaceS α`. -/
theorem cubeUnionWOneSkeleton_subset_surfaceS (α : Fin 3 → ℕ) :
    cubeUnionWOneSkeleton α ⊆ surfaceS α := by
  intro x hx; rw [surfaceS_eq_diff_interior]
  refine ⟨cubeUnionWOneSkeleton_subset_cubeUnionW α hx, fun hint ↦ ?_⟩
  obtain ⟨n, _, _, hcard⟩ := (mem_cubeUnionWOneSkeleton_iff α x).mp hx
  obtain ⟨i₁, i₂, hine, hi₁, hi₂⟩ := exists_two_ne_of_two_le_card hcard
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let a₁ := if x i₁ = (n i₁ : ℝ) then n i₁ else n i₁ + 1
  let a₂ := if x i₂ = (n i₂ : ℝ) then n i₂ else n i₂ + 1
  have ha₁ : x i₁ = (a₁ : ℝ) := by dsimp [a₁]; rcases hi₁ with h | h <;> simp [h]
  have ha₂ : x i₂ = (a₂ : ℝ) := by dsimp [a₂]; rcases hi₂ with h | h <;> simp [h]
  let s₁ := if a₁ % 2 = 0 then -δ else δ; let s₂ := if a₂ % 2 = 0 then -δ else δ
  let f : Fin 3 → ℝ := fun j ↦ if j = i₁ then x i₁ + s₁ else if j = i₂ then x i₂ + s₂ else x j
  have hy_ball : WithLp.toLp 2 f ∈ Metric.ball x ε := by
    refine mem_ball_of_coord_dist_sq_le hε hδ_pos (min_le_left _ _) fun j ↦ ?_
    change dist (f j) (x j) ^ 2 ≤ δ ^ 2; rw [Real.dist_eq]; dsimp [f]
    split_ifs with h1 h2
    · subst h1; dsimp [s₁]; split_ifs <;> simp
    · subst h2; dsimp [s₂]; split_ifs <;> simp
    · simp [sq_nonneg]
  obtain ⟨k, hkC, hyk⟩ := (mem_cubeUnionW_iff α _).mp (hball hy_ball)
  have hodd_step : ∀ {i : Fin 3} {a : ℕ}, x i = (a : ℝ) →
      f i = x i + (if a % 2 = 0 then -δ else δ) → k i % 2 = 1 := by
    intro i a ha hfi; have hky := hyk i; change (k i : ℝ) ≤ f i ∧ f i ≤ (k i : ℝ) + 1 at hky
    rw [hfi, ha] at hky; split_ifs at hky with hev
    · obtain ⟨_, hkeq⟩ := coord_eq_of_mem_Icc_sub hδ_pos hδ_lt_one rfl hky; omega
    · have hkeq := coord_eq_of_mem_Icc_add hδ_pos hδ_lt_one rfl hky; omega
  have hk₁ : k i₁ % 2 = 1 := hodd_step ha₁ (by simp [f, s₁])
  have hk₂ : k i₂ % 2 = 1 := hodd_step ha₂ (by simp [f, hine.symm, s₂])
  exact absurd hkC.1 (not_le_of_gt (card_filter_lt_two_of_two_not hine (by omega) (by omega)))

private lemma cubeSquareFace_subset_surfaceS_of_adj {α : Fin 3 → ℕ} {m : Fin 3 → ℕ}
    (hm : m ∈ allOddCubeIndexSet α) (i : Fin 3) (b : Bool)
    (hadj : b = false → m i = 0 ∨ Function.update m i (m i - 1) ∉ allOddCubeIndexSet α)
    (hadjT : b = true → Function.update m i (m i + 1) ∉ allOddCubeIndexSet α) :
    cubeSquareFace m i b ⊆ surfaceS α := by
  intro y hy; rw [surfaceS_eq_diff_interior]
  refine ⟨(mem_cubeUnionW_iff α y).mpr ⟨m, hm, hy.1⟩, fun hint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  let f : Fin 3 → ℝ := fun j ↦ if j = i then y i + (if b then δ else -δ)
    else if y j ≤ (m j : ℝ) + 1 / 2 then y j + δ else y j - δ
  have hy'_ball : WithLp.toLp 2 f ∈ Metric.ball y ε := by
    refine mem_ball_of_coord_dist_sq_le hε hδ_pos (min_le_left _ _) fun j ↦ ?_
    change dist (f j) (y j) ^ 2 ≤ δ ^ 2; rw [Real.dist_eq]; dsimp [f]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; cases b <;> simp
    · simp only [hji, ↓reduceIte]; split_ifs <;> simp
  obtain ⟨k, hkC, hy'k⟩ := (mem_cubeUnionW_iff α _).mp (hball hy'_ball)
  have hk_ne : ∀ j : Fin 3, j ≠ i → k j = m j := fun j hjne ↦ by
    have hyj := hy.1 j; have hkj := hy'k j
    change (k j : ℝ) ≤ f j ∧ f j ≤ (k j : ℝ) + 1 at hkj
    dsimp [f] at hkj; simp only [hjne, ↓reduceIte] at hkj; split_ifs at hkj <;>
      exact eq_of_nat_cast_le_of_lt_succ (a := m j) (by linarith) (by linarith) hkj.1 hkj.2
  have hki := hy'k i; change (k i : ℝ) ≤ f i ∧ f i ≤ (k i : ℝ) + 1 at hki
  dsimp [f] at hki; simp only [↓reduceIte, hy.2] at hki; cases hb : b
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hki
    obtain ⟨_, hkieq⟩ := coord_eq_of_mem_Icc_sub hδ_pos hδ_lt rfl hki
    rcases hadj hb with hm0 | hnotC
    · omega
    · exact hnotC ((by ext j; by_cases hj : j = i <;> simp [hj, hkieq, hk_ne] :
        k = Function.update m i (m i - 1)) ▸ hkC)
  · simp only [hb, ↓reduceIte] at hki
    have hkieq := coord_eq_of_mem_Icc_add (a := m i + 1) hδ_pos hδ_lt
      (by rw [Nat.cast_add, Nat.cast_one]) hki
    exact (hadjT hb) ((by ext j; by_cases hj : j = i <;> simp [hj, hkieq, hk_ne] :
      k = Function.update m i (m i + 1)) ▸ hkC)

private lemma update_not_mem_allOddCubeIndexSet {α m : Fin 3 → ℕ} {i₁ i₂ : Fin 3} (v : ℕ)
    (hne : i₁ ≠ i₂) (hv : v % 2 = 1) (hm₂ : m i₂ % 2 = 1) :
    Function.update m i₁ v ∉ allOddCubeIndexSet α := fun hmem ↦
  absurd hmem.1 (not_le_of_gt (card_filter_lt_two_of_two_not hne
    (by rw [Function.update_self]; omega) (by rw [Function.update_of_ne hne.symm]; omega)))

private lemma cube_coord_nat_in_open {α n : Fin 3 → ℕ} (hn : n ∈ allOddCubeIndexSet α)
    {i : Fin 3} {r : ℝ} (hr : r = (n i : ℝ) ∨ r = (n i : ℝ) + 1)
    (hne0 : r ≠ 0) (hneα : r ≠ (α i : ℝ)) : ∃ m : ℕ, 1 ≤ m ∧ m < α i ∧ r = (m : ℝ) := by
  let m : ℕ := if r = (n i : ℝ) then n i else n i + 1
  have hmr : r = (m : ℝ) := by dsimp [m]; rcases hr with h | h <;> simp [h]
  refine ⟨m, by by_contra h0; exact hne0 (hmr ▸ by rw [Nat.cast_eq_zero.mpr (by omega)]), ?_, hmr⟩
  have := hn.2 i; have hne : m ≠ α i := fun heq ↦ hneα (hmr ▸ congrArg _ heq)
  dsimp [m] at *; split_ifs at * <;> omega

private lemma mem_surfaceBoundaryOneSkeleton_of_extreme {α n : Fin 3 → ℕ}
    (hn : n ∈ allOddCubeIndexSet α) {x : EuclideanSpace ℝ (Fin 3)}
    (hxT : x ∈ translatedCube n) {i j : Fin 3} (hj : j ≠ i)
    (hxj : x j = (n j : ℝ) ∨ x j = (n j : ℝ) + 1) (hlim : x i = 0 ∨ x i = (α i : ℝ)) :
    x ∈ surfaceBoundaryOneSkeleton α := by
  rcases hlim with hx0 | hxtop
  · have hni : n i = 0 := by
      exact_mod_cast le_antisymm (hx0 ▸ (hxT i).1) (Nat.cast_nonneg (α := ℝ) (n i))
    exact (mem_surfaceBoundaryOneSkeleton_iff α x).mpr ⟨n, hn, i, false,
      cubeSquareFace_subset_surfaceS_of_adj hn i false (fun _ ↦ Or.inl hni) (by simp),
      ⟨⟨hxT, by simp [hx0, hni]⟩, j, hj, hxj⟩⟩
  · have hni : n i + 1 = α i := by
      have hle' : α i ≤ n i + 1 := by exact_mod_cast (hxtop ▸ (hxT i).2 : (α i : ℝ) ≤ (n i : ℝ) + 1)
      have hlt := hn.2 i; omega
    exact (mem_surfaceBoundaryOneSkeleton_iff α x).mpr ⟨n, hn, i, true,
      cubeSquareFace_subset_surfaceS_of_adj hn i true (by simp) fun _ hmem ↦
        by have hbad := hmem.2 i; simp [hni] at hbad, ⟨⟨hxT, by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hxtop, ← hni]; norm_cast⟩, j, hj, hxj⟩⟩

private lemma mem_surfaceBoundaryOneSkeleton_of_cube {α n : Fin 3 → ℕ}
    (hn : n ∈ allOddCubeIndexSet α) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ translatedCubeOneSkeleton n) : x ∈ surfaceBoundaryOneSkeleton α := by
  obtain ⟨hxT, hcard⟩ := hx; obtain ⟨i₁, i₂, hine, hi₁, hi₂⟩ := exists_two_ne_of_two_le_card hcard
  let i₃ := thirdFin3 i₁ i₂
  have hi₃₁ : i₃ ≠ i₁ := thirdFin3_ne_left hine; have hi₃₂ : i₃ ≠ i₂ := thirdFin3_ne_right hine
  by_cases h1 : x i₁ = 0 ∨ x i₁ = (α i₁ : ℝ)
  · exact mem_surfaceBoundaryOneSkeleton_of_extreme hn hxT hine.symm hi₂ h1
  · by_cases h2 : x i₂ = 0 ∨ x i₂ = (α i₂ : ℝ)
    · exact mem_surfaceBoundaryOneSkeleton_of_extreme hn hxT hine hi₁ h2
    · rw [not_or] at h1 h2
      obtain ⟨m₁, hm₁_pos, hm₁_lt, hm₁_eq⟩ := cube_coord_nat_in_open hn hi₁ h1.1 h1.2
      obtain ⟨m₂, hm₂_pos, hm₂_lt, hm₂_eq⟩ := cube_coord_nat_in_open hn hi₂ h2.1 h2.2
      by_cases h3odd : n i₃ % 2 = 1
      · have h1even : n i₁ % 2 = 0 := by
          by_contra hodd1
          exact absurd hn.1 (not_le_of_gt (card_filter_lt_two_of_two_not hi₃₁ (by omega) hodd1))
        rcases hi₁ with hx1 | hx1
        · have hn1_pos : 1 ≤ n i₁ := Nat.pos_of_ne_zero fun h0 ↦ h1.1 (by simp [hx1, h0])
          exact (mem_surfaceBoundaryOneSkeleton_iff α x).mpr ⟨n, hn, i₁, false,
            cubeSquareFace_subset_surfaceS_of_adj hn i₁ false (fun _ ↦ Or.inr
              (update_not_mem_allOddCubeIndexSet (n i₁ - 1) hi₃₁.symm (by omega) h3odd))
              (by simp), ⟨⟨hxT, by simp [hx1]⟩, i₂, hine.symm, hi₂⟩⟩
        · exact (mem_surfaceBoundaryOneSkeleton_iff α x).mpr ⟨n, hn, i₁, true,
            cubeSquareFace_subset_surfaceS_of_adj hn i₁ true (by simp) (fun _ ↦
              update_not_mem_allOddCubeIndexSet (n i₁ + 1) hi₃₁.symm (by omega) h3odd),
            ⟨⟨hxT, by simp [hx1]⟩, i₂, hine.symm, hi₂⟩⟩
      · have h3even : n i₃ % 2 = 0 := by omega
        obtain ⟨k₁, hk₁_lt, hk₁_mod, hk₁_x⟩ := exists_parity_coord hm₁_pos hm₁_lt 1 hm₁_eq
        obtain ⟨k₂, hk₂_lt, hk₂_mod, hk₂_x⟩ := exists_parity_coord hm₂_pos hm₂_lt 0 hm₂_eq
        let m : Fin 3 → ℕ := fun j ↦ if j = i₁ then k₁ else if j = i₂ then k₂ else n j
        have hmC : m ∈ allOddCubeIndexSet α := ⟨two_le_card_of_two_ne hi₃₂.symm
          (by simp [m, hine.symm, hk₂_mod]) (by simp [m, hi₃₁, hi₃₂, h3even]), fun j ↦ by
            dsimp [m]; split_ifs with hj1 hj2 <;>
              [exact hj1 ▸ hk₁_lt; exact hj2 ▸ hk₂_lt; exact hn.2 j]⟩
        have hmT : x ∈ translatedCube m := fun j ↦ by
          dsimp [m]; split_ifs with hj1 hj2
          · subst hj1; rcases hk₁_x with h | h <;> rw [h] <;> constructor <;> linarith
          · subst hj2; rcases hk₂_x with h | h <;> rw [h] <;> constructor <;> linarith
          · exact hxT j
        rcases hk₂_x with hx2 | hx2
        · refine (mem_surfaceBoundaryOneSkeleton_iff α x).mpr ⟨m, hmC, i₂, false,
            cubeSquareFace_subset_surfaceS_of_adj hmC i₂ false (fun _ ↦ by
              if hk₂0 : k₂ = 0 then exact Or.inl (by simp [m, hine.symm, hk₂0])
              else exact Or.inr (update_not_mem_allOddCubeIndexSet (m i₂ - 1) hine.symm
                (by simp [m, hine.symm]; omega) (by simp [m, hk₁_mod]))) (by simp),
            ⟨⟨hmT, by simp [m, hine.symm, hx2]⟩, i₁, hine, by simpa [m] using hk₁_x⟩⟩
        · exact (mem_surfaceBoundaryOneSkeleton_iff α x).mpr ⟨m, hmC, i₂, true,
            cubeSquareFace_subset_surfaceS_of_adj hmC i₂ true (by simp) fun _ ↦
              update_not_mem_allOddCubeIndexSet (m i₂ + 1) hine.symm
                (by simp [m, hine.symm]; omega) (by simp [m, hk₁_mod]),
            ⟨⟨hmT, by simp [m, hine.symm, hx2]⟩, i₁, hine, by simpa [m] using hk₁_x⟩⟩

/-- Any boundary square face contained in `surfaceS α` has its 1-skeleton in
`cubeUnionWOneSkeleton α`. -/
theorem cubeSquareFaceOneSkeleton_subset_cubeUnionWOneSkeleton {α n : Fin 3 → ℕ}
    {i : Fin 3} {b : Bool} (hsub : cubeSquareFace n i b ⊆ surfaceS α) :
    cubeSquareFaceOneSkeleton n i b ⊆ cubeUnionWOneSkeleton α := by
  intro x hx
  let f : Fin 3 → ℝ := fun j ↦
    if j = i then (n i : ℝ) + (if b then 1 else 0) else (n j : ℝ) + 1 / 2
  have hz_face : WithLp.toLp 2 f ∈ cubeSquareFace n i b := ⟨fun j ↦ by
    change (n j : ℝ) ≤ f j ∧ f j ≤ (n j : ℝ) + 1; dsimp [f]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; cases b <;> simp
    · simp only [hji, ↓reduceIte]; constructor <;> linarith, by change f i = _; simp [f]⟩
  obtain ⟨m, hmC, hzm⟩ := (mem_cubeUnionW_iff α _).mp (surfaceS_subset_cubeUnionW α (hsub hz_face))
  have hm_ne : ∀ j : Fin 3, j ≠ i → m j = n j := fun j hjne ↦ by
    have hzmj := hzm j; change (m j : ℝ) ≤ f j ∧ f j ≤ (m j : ℝ) + 1 at hzmj
    dsimp [f] at hzmj; simp only [hjne, ↓reduceIte] at hzmj
    exact eq_of_nat_cast_le_of_lt_succ (a := n j) (by linarith) (by linarith) hzmj.1 hzmj.2
  have hzmi : (m i : ℝ) ≤ f i ∧ f i ≤ (m i : ℝ) + 1 := hzm i
  let c : ℕ := n i + if b then 1 else 0
  have hzc : f i = (c : ℝ) := by cases b <;> simp [f, c]
  have hxi_eq : x i = f i := hx.1.2.trans (by simp [f])
  have h1' : m i ≤ c := by exact_mod_cast (hzc ▸ hzmi.1)
  have h2' : c ≤ m i + 1 := by exact_mod_cast (hzc ▸ hzmi.2)
  have hmi_rel : x i = (m i : ℝ) ∨ x i = (m i : ℝ) + 1 := by
    rcases (by omega : c = m i ∨ c = m i + 1) with h | h <;> [left; right] <;> simp [hxi_eq, hzc, h]
  obtain ⟨⟨hxT, _⟩, j, hjne, hxj⟩ := hx
  refine (mem_cubeUnionWOneSkeleton_iff α x).mpr ⟨m, hmC, fun k ↦ ?_,
    two_le_card_of_two_ne hjne.symm hmi_rel (by rwa [hm_ne j hjne])⟩
  by_cases hki : k = i
  · subst hki; rw [hxi_eq]; exact hzmi
  · rw [hm_ne k hki]; exact hxT k

/-- The 1-skeleton `surfaceBoundaryOneSkeleton α` coincides with `cubeUnionWOneSkeleton α`. -/
theorem surfaceBoundaryOneSkeleton_eq_cubeUnionWOneSkeleton (α : Fin 3 → ℕ) :
    surfaceBoundaryOneSkeleton α = cubeUnionWOneSkeleton α := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨_, _, _, _, h, f⟩ := (mem_surfaceBoundaryOneSkeleton_iff α x).mp hx
    exact cubeSquareFaceOneSkeleton_subset_cubeUnionWOneSkeleton h f
  · obtain ⟨_, hn, hs⟩ := (mem_cubeUnionWOneSkeleton_iff α x).mp hx
    exact mem_surfaceBoundaryOneSkeleton_of_cube hn hs

end CubeOneSkeleton

section GridSkeletonY

/-- The Euclidean 1-skeleton `Y(α)` inside `[0, α 0] × [0, α 1] × [0, α 2]`: points having at
least two integer coordinates. -/
noncomputable def gridSkeletonY (α : Fin 3 → ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ (α i : ℝ)) ∧
    2 ≤ (@Finset.filter (Fin 3) (fun i ↦ ∃ m : ℤ, x i = (m : ℝ))
      (Classical.decPred _) Finset.univ).card}

/-- Definitional unfolding of `gridSkeletonY`. -/
theorem gridSkeletonY_def (α : Fin 3 → ℕ) : gridSkeletonY α =
    {x : EuclideanSpace ℝ (Fin 3) | (∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ (α i : ℝ)) ∧
      2 ≤ (@Finset.filter (Fin 3) (fun i ↦ ∃ m : ℤ, x i = (m : ℝ))
        (Classical.decPred _) Finset.univ).card} := by rfl

/-- Membership characterization of `gridSkeletonY`. -/
@[simp, grind =] theorem mem_gridSkeletonY_iff (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ gridSkeletonY α ↔ (∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ (α i : ℝ)) ∧
      2 ≤ (@Finset.filter (Fin 3) (fun i ↦ ∃ m : ℤ, x i = (m : ℝ))
        (Classical.decPred _) Finset.univ).card := Iff.rfl

/-- Canonical embedding of the vertices of `Combinatorics.Grid.gridGraph α` into
`EuclideanSpace ℝ (Fin 3)`. -/
def gridVertexToEuclidean (α : Fin 3 → ℕ) (v : ∀ i : Fin 3, Fin (α i + 1)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i : Fin 3 ↦ ((v i).val : ℝ)
/-- Definitional unfolding of `gridVertexToEuclidean`. -/
theorem gridVertexToEuclidean_def (α : Fin 3 → ℕ) : gridVertexToEuclidean α = fun v ↦
    WithLp.toLp 2 fun i : Fin 3 ↦ ((v i).val : ℝ) := by rfl
/-- Coordinate evaluation of `gridVertexToEuclidean`. -/
@[simp, grind =] theorem gridVertexToEuclidean_apply (α : Fin 3 → ℕ)
    (v : ∀ i : Fin 3, Fin (α i + 1)) (i : Fin 3) :
    gridVertexToEuclidean α v i = ((v i).val : ℝ) := by rw [gridVertexToEuclidean_def]

/-- `gridVertexToEuclidean α` is injective on the vertex set of `gridGraph α`. -/
theorem gridVertexToEuclidean_injective (α : Fin 3 → ℕ) :
    Function.Injective (gridVertexToEuclidean α) := fun u v huv ↦ by
  ext i; have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) huv
  rw [gridVertexToEuclidean_apply, gridVertexToEuclidean_apply] at hi; exact_mod_cast hi

/-- Every embedded grid vertex lies in `gridSkeletonY α`. -/
theorem gridVertexToEuclidean_mem_gridSkeletonY (α : Fin 3 → ℕ)
    (v : ∀ i : Fin 3, Fin (α i + 1)) : gridVertexToEuclidean α v ∈ gridSkeletonY α := by
  classical
  refine ⟨fun i ↦ ⟨by rw [gridVertexToEuclidean_apply]; exact Nat.cast_nonneg _,
    by rw [gridVertexToEuclidean_apply]; exact_mod_cast Nat.le_of_lt_succ (v i).isLt⟩,
    two_le_card_of_two_ne (by decide : (0 : Fin 3) ≠ 1)
      ⟨((v 0).val : ℤ), by simp⟩ ⟨((v 1).val : ℤ), by simp⟩⟩

/-- Every edge `{u, v}` of `Combinatorics.Grid.gridGraph α` maps to a line segment inside
`gridSkeletonY α`. -/
theorem segment_gridVertexToEuclidean_subset_gridSkeletonY {α : Fin 3 → ℕ}
    {u v : ∀ i : Fin 3, Fin (α i + 1)} (hadj : (Combinatorics.Grid.gridGraph α).Adj u v) :
    segment ℝ (gridVertexToEuclidean α u) (gridVertexToEuclidean α v) ⊆ gridSkeletonY α := by
  classical
  obtain ⟨i, _, hsame⟩ := (Combinatorics.Grid.gridGraph_adj).mp hadj
  intro x ⟨a, b, ha, hb, hab, hx⟩; subst hx
  have hcoord : ∀ j, (a • gridVertexToEuclidean α u + b • gridVertexToEuclidean α v) j =
      a * ((u j).val : ℝ) + b * ((v j).val : ℝ) := fun j ↦ by
    change a * gridVertexToEuclidean α u j + b * gridVertexToEuclidean α v j = _; simp
  refine ⟨fun j ↦ ?_, (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] : (Finset.univ.erase i).card = 2) ▸ Finset.card_le_card fun j hj ↦ ?_⟩
  · have huα : ((u j).val : ℝ) ≤ (α j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (u j).isLt
    have hvα : ((v j).val : ℝ) ≤ (α j : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (v j).isLt
    rw [hcoord j]; constructor <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) (u j).val, Nat.cast_nonneg (α := ℝ) (v j).val]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨((u j).val : ℤ), ?_⟩
    rw [hcoord j, hsame j (Finset.mem_erase.mp hj).1, ← add_mul, hab, one_mul,
      Int.cast_natCast]

private lemma gridSkeletonY_two_nat_coords {α : Fin 3 → ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ gridSkeletonY α) : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ ∃ a₁ a₂ : ℕ,
      a₁ ≤ α i₁ ∧ a₂ ≤ α i₂ ∧ x i₁ = (a₁ : ℝ) ∧ x i₂ = (a₂ : ℝ) := by
  classical
  obtain ⟨hbounds, hcard⟩ := hx
  obtain ⟨i₁, i₂, hine, hi₁, hi₂⟩ := exists_two_ne_of_two_le_card hcard
  obtain ⟨a₁, ha₁_le, ha₁_eq⟩ := nat_cast_of_int_mem_Icc (hbounds i₁).1 (hbounds i₁).2 hi₁
  obtain ⟨a₂, ha₂_le, ha₂_eq⟩ := nat_cast_of_int_mem_Icc (hbounds i₂).1 (hbounds i₂).2 hi₂
  exact ⟨i₁, i₂, hine, a₁, a₂, ha₁_le, ha₂_le, ha₁_eq, ha₂_eq⟩

private lemma exists_fin3GridPt {α : Fin 3 → ℕ} {i₁ i₂ : Fin 3} (hine : i₁ ≠ i₂)
    {a₁ a₂ a₃ : ℕ} (h1 : a₁ ≤ α i₁) (h2 : a₂ ≤ α i₂) (h3 : a₃ ≤ α (thirdFin3 i₁ i₂)) :
    ∃ w : ∀ j : Fin 3, Fin (α j + 1),
      (w i₁).val = a₁ ∧ (w i₂).val = a₂ ∧ (w (thirdFin3 i₁ i₂)).val = a₃ := by
  let w : ∀ j : Fin 3, Fin (α j + 1) := fun j ↦
    if hj1 : j = i₁ then hj1 ▸ ⟨a₁, Nat.lt_succ_of_le h1⟩
    else if hj2 : j = i₂ then hj2 ▸ ⟨a₂, Nat.lt_succ_of_le h2⟩
    else (by rcases fin3_eq_or_eq_or_third hine j with h | h | h <;>
      [exact absurd h hj1; exact absurd h hj2; exact h] : j = thirdFin3 i₁ i₂) ▸
        ⟨a₃, Nat.lt_succ_of_le h3⟩
  exact ⟨w, by simp [w], by simp [w, hine.symm],
    by simp [w, thirdFin3_ne_left hine, thirdFin3_ne_right hine]⟩

/-- Every point of `gridSkeletonY α` is either an embedded grid vertex or lies on the segment of
an edge of `Combinatorics.Grid.gridGraph α`. -/
theorem mem_gridSkeletonY_iff_vertex_or_edge_segment (α : Fin 3 → ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ gridSkeletonY α ↔ (∃ v, x = gridVertexToEuclidean α v) ∨
      ∃ u v, (Combinatorics.Grid.gridGraph α).Adj u v ∧
        x ∈ segment ℝ (gridVertexToEuclidean α u) (gridVertexToEuclidean α v) := by
  constructor
  · intro hx; have hbounds := hx.1
    obtain ⟨i₁, i₂, hine, a₁, a₂, ha₁_le, ha₂_le, ha₁_eq, ha₂_eq⟩ := gridSkeletonY_two_nat_coords hx
    let i₃ := thirdFin3 i₁ i₂
    by_cases hx3_top : x i₃ = (α i₃ : ℝ)
    · left; obtain ⟨w, hw1, hw2, hw3⟩ := exists_fin3GridPt hine ha₁_le ha₂_le (le_refl (α i₃))
      refine ⟨w, ?_⟩; ext j; rw [gridVertexToEuclidean_apply]
      rcases fin3_eq_or_eq_or_third hine j with rfl | rfl | hj3
      · rw [hw1, ha₁_eq]
      · rw [hw2, ha₂_eq]
      · rw [hj3, hw3, hx3_top]
    · right; let n₃ : ℕ := Nat.floor (x i₃)
      have hn₃_lt : n₃ < α i₃ :=
        Nat.floor_lt (hbounds i₃).1 |>.mpr (lt_of_le_of_ne (hbounds i₃).2 hx3_top)
      obtain ⟨u, hu1, hu2, hu3⟩ := exists_fin3GridPt hine ha₁_le ha₂_le hn₃_lt.le
      obtain ⟨v, hv1, hv2, hv3⟩ := exists_fin3GridPt hine ha₁_le ha₂_le (by omega : n₃ + 1 ≤ α i₃)
      have hadj : (Combinatorics.Grid.gridGraph α).Adj u v := (Combinatorics.Grid.gridGraph_adj).mpr
        ⟨i₃, (SimpleGraph.pathGraph_adj).mpr (Or.inl (by rw [hu3, hv3])), fun j hjne ↦ by
          ext; rcases fin3_eq_or_eq_or_third hine j with rfl | rfl | hj3 <;>
            [rw [hu1, hv1]; rw [hu2, hv2]; exact absurd hj3 hjne]⟩
      refine ⟨u, v, hadj, (n₃ : ℝ) + 1 - x i₃, x i₃ - (n₃ : ℝ),
        by linarith [(Nat.lt_floor_add_one (x i₃)).le],
        by linarith [Nat.floor_le (hbounds i₃).1], by ring, ?_⟩
      ext j; change ((n₃ : ℝ) + 1 - x i₃) * gridVertexToEuclidean α u j +
        (x i₃ - (n₃ : ℝ)) * gridVertexToEuclidean α v j = x j
      rw [gridVertexToEuclidean_apply, gridVertexToEuclidean_apply]
      rcases fin3_eq_or_eq_or_third hine j with rfl | rfl | hj3
      · rw [hu1, hv1, ← ha₁_eq]; ring
      · rw [hu2, hv2, ← ha₂_eq]; ring
      · rw [hj3, hu3, hv3, Nat.cast_add, Nat.cast_one]; ring
  · rintro (⟨v, rfl⟩ | ⟨u, v, hadj, hx⟩)
    · exact gridVertexToEuclidean_mem_gridSkeletonY α v
    · exact segment_gridVertexToEuclidean_subset_gridSkeletonY hadj hx

/-- For positive grid parameters, every point of `gridSkeletonY α` lies on an edge segment of
`Combinatorics.Grid.gridGraph α`. -/
theorem exists_adj_mem_segment_of_mem_gridSkeletonY {α : Fin 3 → ℕ}
    (hα : IsPositiveGridParam α) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ gridSkeletonY α) :
    ∃ u v, (Combinatorics.Grid.gridGraph α).Adj u v ∧
      x ∈ segment ℝ (gridVertexToEuclidean α u) (gridVertexToEuclidean α v) := by
  rcases (mem_gridSkeletonY_iff_vertex_or_edge_segment α x).mp hx with
    ⟨w, rfl⟩ | ⟨u, v, hadj, hseg⟩
  · have hpos := hα.one_le 0
    by_cases hlt : (w 0).val < α 0
    · exact ⟨w, Function.update w 0 ⟨(w 0).val + 1, by omega⟩,
        (Combinatorics.Grid.gridGraph_adj).mpr ⟨0, (SimpleGraph.pathGraph_adj).mpr
          (Or.inl (by simp)), fun j hj ↦ (Function.update_of_ne hj _ _).symm⟩,
        left_mem_segment ℝ _ _⟩
    · have h0pos : 1 ≤ (w 0).val := by have := (w 0).isLt; omega
      exact ⟨Function.update w 0 ⟨(w 0).val - 1, by omega⟩, w,
        (Combinatorics.Grid.gridGraph_adj).mpr ⟨0, (SimpleGraph.pathGraph_adj).mpr
          (Or.inl (by simp; omega)), fun j hj ↦ Function.update_of_ne hj _ _⟩,
        right_mem_segment ℝ _ _⟩
  · exact ⟨u, v, hadj, hseg⟩

/-- Every point of `cubeUnionWOneSkeleton α` lies in `gridSkeletonY α`. -/
theorem cubeUnionWOneSkeleton_subset_gridSkeletonY (α : Fin 3 → ℕ) :
    cubeUnionWOneSkeleton α ⊆ gridSkeletonY α := by
  classical
  intro x hx; obtain ⟨n, hnC, hxT, hcard⟩ := (mem_cubeUnionWOneSkeleton_iff α x).mp hx
  refine ⟨fun i ↦ ⟨le_trans (Nat.cast_nonneg (n i)) (hxT i).1,
    le_trans (hxT i).2 (by exact_mod_cast (hnC.2 i : n i + 1 ≤ α i))⟩,
    le_trans hcard (Finset.card_le_card fun i hi ↦ ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rcases hi with h | h <;> [exact ⟨(n i : ℤ), by simp [h]⟩; exact ⟨(n i : ℤ) + 1, by simp [h]⟩]

/-- When all three grid parameters are odd, `gridSkeletonY α` is contained in
`cubeUnionWOneSkeleton α`. -/
theorem gridSkeletonY_subset_cubeUnionWOneSkeleton {α : Fin 3 → ℕ}
    (hodd : ∀ i : Fin 3, α i % 2 = 1) : gridSkeletonY α ⊆ cubeUnionWOneSkeleton α := by
  intro x hx; have hbounds := hx.1
  obtain ⟨i₁, i₂, hine, a₁, a₂, ha₁_le, ha₂_le, ha₁_eq, ha₂_eq⟩ := gridSkeletonY_two_nat_coords hx
  let i₃ := thirdFin3 i₁ i₂
  have hi₃₁ : i₃ ≠ i₁ := thirdFin3_ne_left hine; have hi₃₂ : i₃ ≠ i₂ := thirdFin3_ne_right hine
  let n₁ : ℕ := 2 * (a₁ / 2); let n₂ : ℕ := 2 * (a₂ / 2)
  let n₃ : ℕ := if x i₃ = (α i₃ : ℝ) then α i₃ - 1 else Nat.floor (x i₃)
  have hn₁_lt : n₁ < α i₁ := by have := hodd i₁; dsimp [n₁]; omega
  have hn₂_lt : n₂ < α i₂ := by have := hodd i₂; dsimp [n₂]; omega
  have hn₃_all : n₃ < α i₃ ∧ (n₃ : ℝ) ≤ x i₃ ∧ x i₃ ≤ (n₃ : ℝ) + 1 := by
    have := hodd i₃; dsimp [n₃]; split_ifs with htop
    · refine ⟨by omega, ?_⟩
      rw [htop, Nat.cast_sub (by omega : 1 ≤ α i₃), Nat.cast_one]; constructor <;> linarith
    · exact ⟨Nat.floor_lt (hbounds i₃).1 |>.mpr (lt_of_le_of_ne (hbounds i₃).2 htop),
        Nat.floor_le (hbounds i₃).1, (Nat.lt_floor_add_one (x i₃)).le⟩
  let n : Fin 3 → ℕ := fun j ↦ if j = i₁ then n₁ else if j = i₂ then n₂ else n₃
  refine (mem_cubeUnionWOneSkeleton_iff α x).mpr ⟨n, ⟨two_le_card_of_two_ne hine
    (by simp [n, n₁]) (by simp [n, hine.symm, n₂]), fun j ↦ ?_⟩, fun j ↦ ?_,
    two_le_card_of_two_ne hine ?_ ?_⟩
  · rcases fin3_eq_or_eq_or_third hine j with rfl | rfl | hj3
    · simpa [n] using hn₁_lt
    · simpa [n, hine.symm] using hn₂_lt
    · rw [hj3]; change n i₃ < α i₃; simpa [n, hi₃₁, hi₃₂] using hn₃_all.1
  · rcases fin3_eq_or_eq_or_third hine j with rfl | rfl | hj3
    · simp only [n, ↓reduceIte, ha₁_eq]; norm_cast; dsimp [n₁]; omega
    · simp only [n, hine.symm, ↓reduceIte, ha₂_eq]; norm_cast; dsimp [n₂]; omega
    · rw [hj3]; change (n i₃ : ℝ) ≤ x i₃ ∧ x i₃ ≤ (n i₃ : ℝ) + 1
      simpa [n, hi₃₁, hi₃₂] using hn₃_all.2
  · simp only [n, ↓reduceIte, ha₁_eq]
    rcases (by dsimp [n₁]; omega : a₁ = n₁ ∨ a₁ = n₁ + 1) with h | h <;> simp [h]
  · simp only [n, hine.symm, ↓reduceIte, ha₂_eq]
    rcases (by dsimp [n₂]; omega : a₂ = n₂ ∨ a₂ = n₂ + 1) with h | h <;> simp [h]

/-- When all three grid parameters are odd, `gridSkeletonY α = cubeUnionWOneSkeleton α`. -/
theorem gridSkeletonY_eq_cubeUnionWOneSkeleton {α : Fin 3 → ℕ}
    (hodd : ∀ i : Fin 3, α i % 2 = 1) : gridSkeletonY α = cubeUnionWOneSkeleton α :=
  Set.Subset.antisymm (gridSkeletonY_subset_cubeUnionWOneSkeleton hodd)
    (cubeUnionWOneSkeleton_subset_gridSkeletonY α)

/-- When all three grid parameters are odd, `gridSkeletonY α` is contained in `surfaceS α`. -/
theorem gridSkeletonY_subset_surfaceS {α : Fin 3 → ℕ} (hodd : ∀ i : Fin 3, α i % 2 = 1) :
    gridSkeletonY α ⊆ surfaceS α := by
  rw [gridSkeletonY_eq_cubeUnionWOneSkeleton hodd]; exact cubeUnionWOneSkeleton_subset_surfaceS α

/-- Explicit point `!₂[2, 2, 1 / 2]` lying in `gridSkeletonY ![2, 2, 2] \ cubeUnionW ![2, 2, 2]`. -/
theorem mem_gridSkeletonY_two_two_two_witness :
    !₂[2, 2, (1 / 2 : ℝ)] ∈ gridSkeletonY ![2, 2, 2] \ cubeUnionW ![2, 2, 2] := by
  classical
  let p : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, (1 / 2 : ℝ)]
  refine ⟨⟨fun i ↦ by fin_cases i <;> dsimp [p] <;> norm_num,
    two_le_card_of_two_ne (by decide : (0 : Fin 3) ≠ 1)
      ⟨2, by dsimp [p]; norm_num⟩ ⟨2, by dsimp [p]; norm_num⟩⟩, fun hpW ↦ ?_⟩
  obtain ⟨n, hnC, hpT⟩ := (mem_cubeUnionW_iff ![2, 2, 2] p).mp hpW
  have hp0 : p 0 = 2 := rfl; have hp1 : p 1 = 2 := rfl
  have hn0_lt : n 0 < 2 := hnC.2 0; have hn1_lt : n 1 < 2 := hnC.2 1
  have hn0_ge : 1 ≤ n 0 := by exact_mod_cast (by linarith [hp0, (hpT 0).2] : (1 : ℝ) ≤ n 0)
  have hn1_ge : 1 ≤ n 1 := by exact_mod_cast (by linarith [hp1, (hpT 1).2] : (1 : ℝ) ≤ n 1)
  exact absurd hnC.1 (not_le_of_gt (card_filter_lt_two_of_two_not (by decide : (0 : Fin 3) ≠ 1)
    (by omega) (by omega)))

/-- For `(2, 2, 2)`, `cubeUnionWOneSkeleton ![2, 2, 2]` is a strict subset of
`gridSkeletonY ![2, 2, 2]`. -/
theorem cubeUnionWOneSkeleton_two_two_two_ssubset_gridSkeletonY :
    cubeUnionWOneSkeleton ![2, 2, 2] ⊂ gridSkeletonY ![2, 2, 2] := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cubeUnionWOneSkeleton_subset_gridSkeletonY _, fun heq ↦ ?_⟩
  obtain ⟨hpY, hpW⟩ := mem_gridSkeletonY_two_two_two_witness
  rw [← heq] at hpY; exact hpW (cubeUnionWOneSkeleton_subset_cubeUnionW ![2, 2, 2] hpY)

end GridSkeletonY

end Papers.arxiv_2104_12270
