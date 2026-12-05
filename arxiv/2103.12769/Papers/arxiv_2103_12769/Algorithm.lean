module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Bozóki, Gábor Domokos, Flórián
   Kovács, Krisztina Regős, "Mono-monostatic polyhedra with uniform point masses have at least 8
   vertices", arXiv:2103.12769, https://arxiv.org/abs/2103.12769, DOI:
   https://doi.org/10.1016/j.ijsolstr.2021.111276. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2103_12769.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shadowing Systems and Reduction Algorithm for Mono-Unstable Polytopes

Formalization of Section 3 of Bozóki, Domokos, Kovács, and Regős, *Mono-monostatic polyhedra with
uniform point masses have at least 8 vertices* (`arXiv:2103.12769`):
- 0-skeleton centroid (`main.tex:140, 412, 489-493`) and interior membership,
- farthest vertex `p₁` (`def:firstvertex`), unconditional Lemma L394, and `1 ≤ U(P)`,
- mono-unstable polytopes `U(P) = 1` and Lemma `lem:mono` (weak and nondegenerate matrix forms),
- lower-triangular shadowing systems `ShadowingSystem V` (`eq:main`, `def:expand`, Remark L461)
  with exact count `(V - 1)!`, reduction (`s2`, `s3`), and Scenario 1 nonexistence criterion,
- 3D rigid-motion and scaling normalization (`ss:initial`, eq. `43`, `unitbound`).

## Main declarations

- `zeroSkeletonCentroid`, `zeroSkeletonCentroid_eq_inv_smul_sum`,
  `sum_vertexVec_zeroSkeletonCentroid_eq_zero`, `zeroSkeletonCentroid_mem_interior`
- `IsFarthestVertex`, `exists_isFarthestVertex`, `isUnstableEquilibrium_of_isFarthestVertex`,
  `one_le_unstableEquilibriumCount`
- `IsMonoUnstable`, `exists_weakVertexShadows_of_isMonoUnstable`,
  `exists_vertexShadowingMatrix_neg_one_of_isMonoUnstable`
- `ShadowingSystem`, `card_shadowingSystem`, `SatisfiesShadowingSystem`, `IsZeroSkeletonBalanced`,
  `exists_shadowingSystem_of_isMonoUnstable`, `not_isMonoUnstable_zeroSkeleton_of_forall_unsolvable`
- `HasInitialConditions3D`, `exists_normalized_3D_solution`,
  `exists_normalized_3D_shadowingSystem_of_isMonoUnstable`,
  `not_isMonoUnstable_zeroSkeleton_3D_of_forall_unsolvable`
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Convex Set

/-! ### 1. Zero-skeleton centroid -/

section ZeroSkeletonCentroid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The 0-skeleton center of mass of a subset `P` (uniform unit point masses at its extreme
points), defined as `Finset.centroid ℝ h.toFinset id` when `P.extremePoints ℝ` is finite and `0`
otherwise. -/
noncomputable def zeroSkeletonCentroid (P : Set E) : E :=
  @dite _ ((P.extremePoints ℝ).Finite) (Classical.propDecidable _)
    (fun h ↦ h.toFinset.centroid ℝ id) (fun _ ↦ 0)

/-- Evaluation of `zeroSkeletonCentroid P` when `P.extremePoints ℝ` is finite. -/
theorem zeroSkeletonCentroid_eq_centroid {P : Set E} (h : (P.extremePoints ℝ).Finite) :
    zeroSkeletonCentroid P = h.toFinset.centroid ℝ id := by
  simp [zeroSkeletonCentroid, h]

/-- Explicit average formula for `zeroSkeletonCentroid P` over any enumeration of the extreme
points of a nonempty polytope `P`. -/
theorem zeroSkeletonCentroid_eq_inv_smul_sum {P : Set E} (hP : IsPolytope P)
    {V : ℕ} (hV : 0 < V) (p : Fin V ≃ P.extremePoints ℝ) :
    zeroSkeletonCentroid P = ((V : ℝ)⁻¹) • ∑ i : Fin V, (p i).1 := by
  classical
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  rw [zeroSkeletonCentroid_eq_centroid hfin]
  have hcard : hfin.toFinset.card = V := by
    rw [← Fintype.card_coe]
    let e : hfin.toFinset ≃ Fin V :=
      { toFun := fun x ↦ p.symm ⟨x.1, hfin.mem_toFinset.mp x.2⟩
        invFun := fun i ↦ ⟨(p i).1, hfin.mem_toFinset.mpr (p i).2⟩
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
    simpa using Fintype.card_congr e
  have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hne)]
  simp only [id_eq, Finset.centroidWeights_apply, hcard]
  rw [← Finset.smul_sum]
  congr 1
  refine Finset.sum_bij (fun x hx ↦ p.symm ⟨x, hfin.mem_toFinset.mp hx⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x hx y hy hxy ↦ congrArg Subtype.val (p.symm.injective hxy :
      (⟨x, hfin.mem_toFinset.mp hx⟩ : P.extremePoints ℝ) = ⟨y, hfin.mem_toFinset.mp hy⟩))
    (fun i _ ↦ ⟨(p i).1, hfin.mem_toFinset.mpr (p i).2, by simp⟩) (fun _ _ ↦ by simp)

/-- For any polytope `P` and vertex enumeration `p`, the vertex vectors relative to the
0-skeleton centroid sum to zero (balance equation `s3`). -/
theorem sum_vertexVec_zeroSkeletonCentroid_eq_zero {P : Set E} (hP : IsPolytope P)
    {V : ℕ} (p : Fin V ≃ P.extremePoints ℝ) :
    ∑ i : Fin V, vertexVec (zeroSkeletonCentroid P) (p i).1 = 0 := by
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · simp
  · simp only [vertexVec_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, zeroSkeletonCentroid_eq_inv_smul_sum hP hV p, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hV.ne'), one_smul, sub_self]

/-- For a convex polytope `P` with nonempty interior, the 0-skeleton centroid lies in
`interior P`. -/
theorem zeroSkeletonCentroid_mem_interior {P : Set E} (hP : IsPolytope P)
    (hint : (interior P).Nonempty) :
    zeroSkeletonCentroid P ∈ interior P := by
  classical
  obtain ⟨x₀, hx₀⟩ := hint
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  set S : Finset E := hfin.toFinset
  have hS_coe : (S : Set E) = P.extremePoints ℝ := hfin.coe_toFinset
  have hx₀_hull : x₀ ∈ convexHull ℝ (S : Set E) := by
    rw [hS_coe, ← hP.convexHull_extremePoints]; exact interior_subset hx₀
  obtain ⟨w, hw0, hw1, hx₀_cm⟩ := Finset.convexHull_eq S |>.subset hx₀_hull
  have hSne : S.Nonempty := by
    by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe; simp [hSe] at hw1
  set n : ℝ := (S.card : ℝ)
  have hcard_pos : 0 < n := Nat.cast_pos.mpr hSne.card_pos
  have hnn : (S.card : ℝ) * n⁻¹ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  set ε : ℝ := 1 / (2 * n)
  have hε_pos : 0 < ε := by positivity
  have h1mε_pos : 0 < 1 - ε := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hSne.card_pos
    have : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  let u : E → ℝ := fun v ↦ (n⁻¹ - ε * w v) / (1 - ε)
  have hu0 : ∀ v ∈ S, 0 ≤ u v := fun v hv ↦ by
    refine div_nonneg ?_ h1mε_pos.le
    have hw_le : w v ≤ 1 := by linarith [Finset.single_le_sum (fun x hx ↦ hw0 x hx) hv]
    have h1 : ε * w v ≤ ε := by simpa using mul_le_mul_of_nonneg_left hw_le hε_pos.le
    have h2 : ε ≤ n⁻¹ := by
      have : 1 / (2 * n) ≤ 1 / n := (div_le_div_iff₀ (by positivity) hcard_pos).mpr (by linarith)
      simpa [ε, one_div] using this
    linarith
  have hu1 : ∑ v ∈ S, u v = 1 := by
    simp only [u, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, hw1, mul_one]
    rw [hnn, div_self h1mε_pos.ne']
  have hyP : S.centerMass u id ∈ P := by
    rw [hP.convexHull_extremePoints, ← hS_coe]
    exact Finset.centerMass_mem_convexHull S hu0 (by rw [hu1]; exact zero_lt_one) (fun _ hv ↦ hv)
  have hcent : zeroSkeletonCentroid P = S.centerMass (fun _ ↦ n⁻¹) id := by
    rw [zeroSkeletonCentroid_eq_centroid hfin, Finset.centroid_eq_centerMass]
    · rfl
    · exact hSne
  have hcombo : (1 - ε) • S.centerMass u id + ε • x₀ = zeroSkeletonCentroid P := by
    rw [hcent, ← hx₀_cm,
      Finset.centerMass_eq_of_sum_1 S id hu1, Finset.centerMass_eq_of_sum_1 S id hw1,
      Finset.centerMass_eq_of_sum_1 S id (by simp only [Finset.sum_const, nsmul_eq_mul]; exact hnn)]
    simp only [id_eq, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [u]
    field_simp [h1mε_pos.ne']
    ring
  rw [← hcombo]
  exact hP.convex.combo_self_interior_mem_interior hyP hx₀ h1mε_pos.le hε_pos (by ring)

end ZeroSkeletonCentroid

/-! ### 2. Farthest vertex and Lemma L394 -/

section FarthestVertex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition `def:firstvertex`: `p` is a farthest vertex of `P` from the center of mass `o` if
`p` is an extreme point of `P` maximizing `‖vertexVec o q‖` over `q ∈ P.extremePoints ℝ`. -/
def IsFarthestVertex (P : Set E) (o p : E) : Prop :=
  p ∈ P.extremePoints ℝ ∧ ∀ q ∈ P.extremePoints ℝ, ‖vertexVec o q‖ ≤ ‖vertexVec o p‖

theorem isFarthestVertex_def (P : Set E) (o p : E) :
    IsFarthestVertex P o p =
      (p ∈ P.extremePoints ℝ ∧ ∀ q ∈ P.extremePoints ℝ, ‖vertexVec o q‖ ≤ ‖vertexVec o p‖) := rfl

@[simp]
theorem isFarthestVertex_iff {P : Set E} {o p : E} :
    IsFarthestVertex P o p ↔
      p ∈ P.extremePoints ℝ ∧ ∀ q ∈ P.extremePoints ℝ, ‖vertexVec o q‖ ≤ ‖vertexVec o p‖ :=
  Iff.rfl

/-- Every nonempty convex polytope has a farthest vertex from any center of mass `o`. -/
theorem exists_isFarthestVertex {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) (o : E) :
    ∃ p : E, IsFarthestVertex P o p := by
  classical
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  have hSne : hfin.toFinset.Nonempty := by
    by_contra hSe
    rw [Finset.not_nonempty_iff_eq_empty] at hSe
    exact hne.ne_empty (by
      rw [hP.convexHull_extremePoints, ← hfin.coe_toFinset, hSe, Finset.coe_empty,
        convexHull_empty])
  obtain ⟨p, hpS, hpmax⟩ :=
    Finset.exists_max_image hfin.toFinset (fun q ↦ ‖vertexVec o q‖) hSne
  exact ⟨p, hfin.mem_toFinset.mp hpS, fun q hq ↦ hpmax q (hfin.mem_toFinset.mpr hq)⟩

/-- **Lemma (Section 3.2, `main.tex:394`)**: any farthest vertex `p` of a convex polytope `P`
always carries a nondegenerate unstable equilibrium (unconditionally). -/
theorem isUnstableEquilibrium_of_isFarthestVertex {P : Set E} (hP : IsPolytope P) {o p : E}
    (hfar : IsFarthestVertex P o p) :
    IsUnstableEquilibrium P o p := by
  rw [isUnstableEquilibrium_iff_forall_not_weakVertexShadows hP hfar.1]
  intro q hq hqp hsh
  exact not_lt_of_ge (hfar.2 q hq)
    (norm_lt_of_weakVertexShadows (fun h ↦ hqp (sub_left_inj.mp h).symm) hsh)

/-- Every nonempty convex polytope has at least one nondegenerate unstable equilibrium with respect
to any center of mass `o`. -/
theorem one_le_unstableEquilibriumCount {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) (o : E) :
    1 ≤ unstableEquilibriumCount P o := by
  obtain ⟨p, hfar⟩ := exists_isFarthestVertex hP hne o
  have hfin : {v : E | IsUnstableEquilibrium P o v}.Finite :=
    hP.extremePoints_finite.subset fun _ hv ↦ hv.1
  rw [unstableEquilibriumCount_def]
  exact (Set.ncard_pos hfin).mpr ⟨p, isUnstableEquilibrium_of_isFarthestVertex hP hfar⟩

end FarthestVertex

/-! ### 3. Mono-unstable polytopes and Lemma `lem:mono` -/

section MonoUnstable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A polytope `P` is **mono-unstable** with respect to center of mass `o` if `U(P) = 1`. -/
def IsMonoUnstable (P : Set E) (o : E) : Prop :=
  unstableEquilibriumCount P o = 1

theorem isMonoUnstable_def (P : Set E) (o : E) :
    IsMonoUnstable P o = (unstableEquilibriumCount P o = 1) := rfl

@[simp]
theorem isMonoUnstable_iff {P : Set E} {o : E} :
    IsMonoUnstable P o ↔ unstableEquilibriumCount P o = 1 := Iff.rfl

/-- **Lemma `lem:mono`** (unconditional weak-shadowing form): in a mono-unstable polytope `P` with
farthest vertex `p₁`, every other vertex `p ≠ p₁` is weakly shadowed by some distinct vertex
`q`. -/
theorem exists_weakVertexShadows_of_isMonoUnstable {P : Set E} (hP : IsPolytope P)
    {o p₁ : E} (hmono : IsMonoUnstable P o) (hfar : IsFarthestVertex P o p₁)
    {p : E} (hp : p ∈ P.extremePoints ℝ) (hpp₁ : p ≠ p₁) :
    ∃ q ∈ P.extremePoints ℝ, q ≠ p ∧ WeakVertexShadows (vertexVec o p) (vertexVec o q) := by
  have hp₁_eq := isUnstableEquilibrium_of_isFarthestVertex hP hfar
  have hnot_eq : ¬ IsUnstableEquilibrium P o p := fun hp_eq ↦ by
    have hfin : {v : E | IsUnstableEquilibrium P o v}.Finite :=
      hP.extremePoints_finite.subset fun _ hv ↦ hv.1
    have hpair : ({p, p₁} : Set E) ⊆ {v : E | IsUnstableEquilibrium P o v} := by
      rintro v (rfl | rfl)
      · exact hp_eq
      · exact hp₁_eq
    have hcard := Set.ncard_le_ncard hpair hfin
    rw [Set.ncard_pair hpp₁] at hcard
    have h1 : {v : E | IsUnstableEquilibrium P o v}.ncard = 1 := hmono
    omega
  rw [isUnstableEquilibrium_iff_forall_not_weakVertexShadows hP hp] at hnot_eq
  push Not at hnot_eq
  exact hnot_eq

/-- **Lemma `lem:mono`** (strict shadowing-matrix form under nondegeneracy): in a mono-unstable
polytope whose vertex vectors satisfy `⟪r i - r j, r i⟫ ≠ 0` for `i ≠ j`, every row `i ≠ i₁`
(where `p i₁` is a farthest vertex) contains an entry `-1` in the vertex shadowing matrix. -/
theorem exists_vertexShadowingMatrix_neg_one_of_isMonoUnstable {P : Set E} (hP : IsPolytope P)
    {V : ℕ} {o : E} (p : Fin V ≃ P.extremePoints ℝ)
    (hmono : IsMonoUnstable P o) {i₁ : Fin V} (hfar : IsFarthestVertex P o (p i₁).1)
    (hnd : ∀ i j : Fin V, i ≠ j →
      ⟪vertexVec o (p i).1 - vertexVec o (p j).1, vertexVec o (p i).1⟫ ≠ 0)
    {i : Fin V} (hi : i ≠ i₁) :
    ∃ j : Fin V, vertexShadowingMatrix (fun k ↦ vertexVec o (p k).1) i j = -1 := by
  have hpne : (p i).1 ≠ (p i₁).1 := fun h ↦ hi (p.injective (Subtype.ext h))
  obtain ⟨q, hq, hqp, hsh⟩ :=
    exists_weakVertexShadows_of_isMonoUnstable hP hmono hfar (p i).2 hpne
  let j : Fin V := p.symm ⟨q, hq⟩
  have hij : i ≠ j := fun h ↦ hqp (by simpa [j] using (congrArg (fun k ↦ (p k).1) h).symm)
  have hstrict : VertexShadows (vertexVec o (p i).1) (vertexVec o (p j).1) :=
    lt_of_le_of_ne (by simpa [j, weakVertexShadows_iff] using hsh) (hnd i j hij)
  exact ⟨j, (vertexShadowingMatrix_eq_neg_one_iff _ i j).mpr hstrict⟩

end MonoUnstable

/-! ### 4. Lower-triangular shadowing systems (`eq:main`, `def:expand`, Remark L461) -/

section ShadowingSystems

/-- A lower-triangular **shadowing system** on `V` vertices (`def:expand`, `eq:main`): each vertex
`i > 0` is assigned a parent `parent i < i` that shadows it, while `parent 0 = 0` (when `V > 0`).
The `(V - 1)!` choices of `parent` enumerate the systems of the `(d, h, V)`-expansion. -/
structure ShadowingSystem (V : ℕ) where
  /-- Index of the vertex shadowing vertex `i` (with `parent 0 = 0` when `0 < V`). -/
  parent : Fin V → Fin V
  /-- Normalization at the farthest vertex `0`. -/
  parent_zero : ∀ h : 0 < V, parent ⟨0, h⟩ = ⟨0, h⟩
  /-- Lower-triangularity (`parent i < i` for all `i > 0`). -/
  parent_lt : ∀ i : Fin V, 0 < i.val → (parent i).val < i.val
  deriving DecidableEq

@[ext]
theorem ShadowingSystem.ext {V : ℕ} {s t : ShadowingSystem V}
    (h : ∀ i : Fin V, s.parent i = t.parent i) : s = t := by
  cases s; cases t; congr 1; funext i; exact h i

/-- Equivalence between `ShadowingSystem V` and dependent tuples
`∀ i : Fin V, Fin (max 1 i.val)`. -/
def shadowingSystemEquivPi (V : ℕ) :
    ShadowingSystem V ≃ (∀ i : Fin V, Fin (max 1 i.val)) where
  toFun s i := ⟨(s.parent i).val, by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · have hi : i = ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext h0
      rw [hi, s.parent_zero]; simp
    · exact lt_of_lt_of_le (s.parent_lt i hpos) (le_max_right 1 i.val)⟩
  invFun f :=
    { parent := fun i ↦ ⟨(f i).val, by have := (f i).isLt; have := i.isLt; omega⟩
      parent_zero := fun h ↦ Fin.ext (by have := (f ⟨0, h⟩).isLt; dsimp at this ⊢; omega)
      parent_lt := fun i hi ↦ by have := (f i).isLt; dsimp; omega }
  left_inv _ := by ext i; rfl
  right_inv _ := by funext i; apply Fin.ext; rfl

instance instFintypeShadowingSystem (V : ℕ) : Fintype (ShadowingSystem V) :=
  Fintype.ofEquiv _ (shadowingSystemEquivPi V).symm

/-- Exact count of shadowing systems (`def:expand`): for `V ≥ 1`, there are `(V - 1)!` distinct
lower-triangular shadowing systems. -/
theorem card_shadowingSystem {V : ℕ} (hV : 1 ≤ V) :
    Fintype.card (ShadowingSystem V) = (V - 1).factorial := by
  rw [Fintype.card_congr (shadowingSystemEquivPi V), Fintype.card_pi]
  simp only [Fintype.card_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hV
  clear hV
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, max_eq_right (by omega : 1 ≤ k + 1),
      Nat.factorial_succ, mul_comm]

section BalanceEq

variable {E : Type*} [AddCommMonoid E]

/-- A vector configuration `r : Fin V → E` satisfies the 0-skeleton balance equation (`s3`) if its
vectors sum to `0`. -/
def IsZeroSkeletonBalanced {V : ℕ} (r : Fin V → E) : Prop :=
  ∑ i : Fin V, r i = 0

theorem isZeroSkeletonBalanced_def {V : ℕ} (r : Fin V → E) :
    IsZeroSkeletonBalanced r = (∑ i : Fin V, r i = 0) := rfl

@[simp]
theorem isZeroSkeletonBalanced_iff {V : ℕ} {r : Fin V → E} :
    IsZeroSkeletonBalanced r ↔ ∑ i : Fin V, r i = 0 := Iff.rfl

end BalanceEq

section ShadowingSolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector configuration `r : Fin V → E` satisfies a shadowing system `sys` (`s2`) if every
vertex `i > 0` is weakly shadowed by its assigned parent `sys.parent i`. -/
def SatisfiesShadowingSystem {V : ℕ} (sys : ShadowingSystem V) (r : Fin V → E) : Prop :=
  ∀ i : Fin V, 0 < i.val → WeakVertexShadows (r i) (r (sys.parent i))

theorem satisfiesShadowingSystem_def {V : ℕ} (sys : ShadowingSystem V) (r : Fin V → E) :
    SatisfiesShadowingSystem sys r =
      (∀ i : Fin V, 0 < i.val → WeakVertexShadows (r i) (r (sys.parent i))) := rfl

/-- Inner-product form of `SatisfiesShadowingSystem` matching equation `s2`:
`⟪r i, r i⟫ ≤ ⟪r i, r (sys.parent i)⟫` for all `i > 0`. -/
theorem satisfiesShadowingSystem_iff_inner {V : ℕ} {sys : ShadowingSystem V} {r : Fin V → E} :
    SatisfiesShadowingSystem sys r ↔
      ∀ i : Fin V, 0 < i.val → ⟪r i, r i⟫ ≤ ⟪r i, r (sys.parent i)⟫ := by
  refine forall₂_congr fun i _ ↦ ?_
  rw [weakVertexShadows_iff_norm_sq_le_inner, real_inner_self_eq_norm_sq, real_inner_comm]

private noncomputable def extremePointsEquivFin {P : Set E} (hP : IsPolytope P)
    {V : ℕ} (hcard : (P.extremePoints ℝ).ncard = V) : Fin V ≃ P.extremePoints ℝ := by
  classical
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  have hcard_f : hfin.toFinset.card = V := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]
  exact (hfin.toFinset.equivFinOfCardEq hcard_f).symm.trans
    { toFun := fun x ↦ ⟨x.1, hfin.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Remark L461 + Section 3.5 Scenario 1**: every mono-unstable polytope `P` with `V ≥ 2`
vertices admits a norm-decreasing vertex ordering `σ : Fin V ≃ Fin V` and a lower-triangular
shadowing system `sys : ShadowingSystem V` whose vertex vectors `r i = vertexVec o (p (σ i))`
satisfy norm antitonicity, injectivity, `r 0 ≠ 0`, `SatisfiesShadowingSystem sys r` (`s2`),
`‖r i‖ < ‖r 0‖` for `i > 0`, and `IsZeroSkeletonBalanced r` (`s3`) when
`o = zeroSkeletonCentroid P`. -/
theorem exists_shadowingSystem_of_isMonoUnstable {P : Set E} (hP : IsPolytope P)
    {V : ℕ} (hV : 2 ≤ V) {o : E} (p : Fin V ≃ P.extremePoints ℝ)
    (hmono : IsMonoUnstable P o) :
    ∃ (σ : Fin V ≃ Fin V) (sys : ShadowingSystem V),
      let r : Fin V → E := fun i ↦ vertexVec o (p (σ i)).1
      Antitone (fun i ↦ ‖r i‖) ∧
      Function.Injective r ∧
      r ⟨0, by omega⟩ ≠ 0 ∧
      SatisfiesShadowingSystem sys r ∧
      (∀ i : Fin V, 0 < i.val → ‖r i‖ < ‖r ⟨0, by omega⟩‖) ∧
      (o = zeroSkeletonCentroid P → IsZeroSkeletonBalanced r) := by
  classical
  let σ : Fin V ≃ Fin V := Tuple.sortDesc (fun i : Fin V ↦ ‖vertexVec o (p i).1‖)
  let r : Fin V → E := fun i ↦ vertexVec o (p (σ i)).1
  have hanti : Antitone (fun i ↦ ‖r i‖) :=
    Tuple.antitone_sortDesc (fun i : Fin V ↦ ‖vertexVec o (p i).1‖)
  have hinj : Function.Injective r := fun i j hij ↦
    σ.injective (p.injective (Subtype.ext (sub_left_inj.mp hij)))
  have hfar : IsFarthestVertex P o (p (σ ⟨0, by omega⟩)).1 := by
    refine ⟨(p (σ ⟨0, by omega⟩)).2, fun q hq ↦ ?_⟩
    let j : Fin V := σ.symm (p.symm ⟨q, hq⟩)
    simpa [r, j] using hanti (show (⟨0, by omega⟩ : Fin V) ≤ j from Nat.zero_le j.val)
  have hex_parent : ∀ i : Fin V, 0 < i.val →
      ∃ j : Fin V, j.val < i.val ∧ WeakVertexShadows (r i) (r j) := fun i hi ↦ by
    have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hpne : (p (σ i)).1 ≠ (p (σ ⟨0, by omega⟩)).1 := fun h ↦
      hi0 (σ.injective (p.injective (Subtype.ext h)))
    obtain ⟨q, hq, hqp, hsh⟩ :=
      exists_weakVertexShadows_of_isMonoUnstable hP hmono hfar (p (σ i)).2 hpne
    let j : Fin V := σ.symm (p.symm ⟨q, hq⟩)
    have hsh_ij : WeakVertexShadows (r i) (r j) := by simpa [r, j] using hsh
    have hne_ij : r i ≠ r j := fun h ↦ hqp (by simpa [r, j] using (sub_left_inj.mp h).symm)
    have hnorm_lt : ‖r i‖ < ‖r j‖ := norm_lt_of_weakVertexShadows hne_ij hsh_ij
    exact ⟨j, by by_contra hge; exact not_lt_of_ge (hanti (not_lt.mp hge)) hnorm_lt, hsh_ij⟩
  let parentFn : Fin V → Fin V := fun i ↦
    if hi : 0 < i.val then (hex_parent i hi).choose else ⟨0, by omega⟩
  let sys : ShadowingSystem V :=
    { parent := parentFn
      parent_zero := fun _ ↦ by simp [parentFn]
      parent_lt := fun i hi ↦ by
        simp only [parentFn, hi, ↓reduceDIte]; exact (hex_parent i hi).choose_spec.1 }
  have hsat : SatisfiesShadowingSystem sys r := fun i hi ↦ by
    simp only [sys, parentFn, hi, ↓reduceDIte]; exact (hex_parent i hi).choose_spec.2
  have hstrict0 : ∀ i : Fin V, 0 < i.val → ‖r i‖ < ‖r ⟨0, by omega⟩‖ := fun i hi ↦ by
    have hne : r i ≠ r (sys.parent i) := fun h ↦ by
      have heq := congrArg Fin.val (hinj h); have hlt := sys.parent_lt i hi; omega
    exact lt_of_lt_of_le (norm_lt_of_weakVertexShadows hne (hsat i hi))
      (hanti (show (⟨0, by omega⟩ : Fin V) ≤ sys.parent i from Nat.zero_le _))
  have hr0_ne : r ⟨0, by omega⟩ ≠ 0 :=
    norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (hstrict0 ⟨1, by omega⟩ (by simp)))
  have hbal : o = zeroSkeletonCentroid P → IsZeroSkeletonBalanced r := by
    rintro rfl
    simpa [r, isZeroSkeletonBalanced_iff] using
      sum_vertexVec_zeroSkeletonCentroid_eq_zero hP (σ.trans p)
  exact ⟨σ, sys, hanti, hinj, hr0_ne, hsat, hstrict0, hbal⟩

/-- **Section 3.5 Scenario 1 (Nonexistence criterion)**: if no shadowing system `sys` on `V ≥ 2`
vertices admits a nonzero 0-skeleton balanced solution `r : Fin V → E`, then no convex polytope in
`E` with `V` vertices is mono-unstable for its 0-skeleton centroid. -/
theorem not_isMonoUnstable_zeroSkeleton_of_forall_unsolvable {V : ℕ} (hV : 2 ≤ V)
    (hunsolv : ∀ sys : ShadowingSystem V, ¬ ∃ r : Fin V → E,
      r ⟨0, by omega⟩ ≠ 0 ∧ IsZeroSkeletonBalanced r ∧ SatisfiesShadowingSystem sys r)
    {P : Set E} (hP : IsPolytope P) (hcard : (P.extremePoints ℝ).ncard = V) :
    ¬ IsMonoUnstable P (zeroSkeletonCentroid P) := fun hmono ↦ by
  let p := extremePointsEquivFin hP hcard
  obtain ⟨σ, sys, _, _, hr0, hsat, _, hbal⟩ :=
    exists_shadowingSystem_of_isMonoUnstable hP hV p hmono
  exact hunsolv sys ⟨fun i ↦ vertexVec (zeroSkeletonCentroid P) (p (σ i)).1, hr0, hbal rfl, hsat⟩

end ShadowingSolutions

end ShadowingSystems

/-! ### 5. Three-dimensional rigid-motion normalization (`ss:initial`, `43`, `unitbound`) -/

section Normalization3D

/-- Initial conditions (`43`, `main.tex:498-505`) for a 3-dimensional `(3, 0, V)` shadowing
system: the farthest vertex is normalized to `r 0 = (1, 0, 0)` and the second vertex lies in the
horizontal plane `(r 1) 2 = 0`. -/
def HasInitialConditions3D {V : ℕ} (hV : 2 ≤ V) (r : Fin V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  r ⟨0, by omega⟩ = EuclideanSpace.single 0 1 ∧ (r ⟨1, by omega⟩).ofLp 2 = 0

theorem hasInitialConditions3D_def {V : ℕ} (hV : 2 ≤ V)
    (r : Fin V → EuclideanSpace ℝ (Fin 3)) :
    HasInitialConditions3D hV r =
      (r ⟨0, by omega⟩ = EuclideanSpace.single 0 1 ∧ (r ⟨1, by omega⟩).ofLp 2 = 0) := rfl

@[simp]
theorem hasInitialConditions3D_iff {V : ℕ} (hV : 2 ≤ V)
    {r : Fin V → EuclideanSpace ℝ (Fin 3)} :
    HasInitialConditions3D hV r ↔
      r ⟨0, by omega⟩ = EuclideanSpace.single 0 1 ∧ (r ⟨1, by omega⟩).ofLp 2 = 0 := Iff.rfl

private lemma exists_linearIsometryEquiv_3D_align
    (u w : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      T u = EuclideanSpace.single 0 1 ∧ (T w).ofLp 2 = 0 := by
  classical
  let w_perp : EuclideanSpace ℝ (Fin 3) := w - ⟪w, u⟫ • u
  have hw_orth : ⟪u, w_perp⟫ = 0 := by
    simp only [w_perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, real_inner_comm w u, sub_self]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by simp
  by_cases hwp : w_perp = 0
  · let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 0 then u else 0
    have horth : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      obtain rfl := mem_singleton_iff.mp hi; obtain rfl := mem_singleton_iff.mp hj; simp [v, hu]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b 0 = u := by simpa [v] using hb 0 (mem_singleton 0)
    refine ⟨b.repr, by rw [← hb0, b.repr_self], ?_⟩
    rw [sub_eq_zero.mp hwp, map_smul, ← hb0, b.repr_self]; simp
  · let e₁ : EuclideanSpace ℝ (Fin 3) := (‖w_perp‖)⁻¹ • w_perp
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwp)]
    have he₁_orth : ⟪u, e₁⟫ = 0 := by simp [e₁, real_inner_smul_right, hw_orth]
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if i = 0 then u else if i = 1 then e₁ else 0
    have horth : Orthonormal ℝ (({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)).domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [v, hu]
      · have h01 : (⟨0, Or.inl rfl⟩ : ({(0 : Fin 3), 1} : Set (Fin 3))) ≠ ⟨1, Or.inr rfl⟩ := by
          decide
        simp [v, he₁_orth, h01]
      · have h10 : (⟨1, Or.inr rfl⟩ : ({(0 : Fin 3), 1} : Set (Fin 3))) ≠ ⟨0, Or.inl rfl⟩ := by
          decide
        have he₁_orth' : ⟪e₁, u⟫ = 0 := by rw [real_inner_comm]; exact he₁_orth
        simp [v, he₁_orth', h10]
      · simp [v, he₁_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b 0 = u := by simpa [v] using hb 0 (Or.inl rfl)
    have hb1 : b 1 = e₁ := by simpa [v] using hb 1 (Or.inr rfl)
    refine ⟨b.repr, by rw [← hb0, b.repr_self], ?_⟩
    have hw_decomp : w = ⟪w, u⟫ • u + ‖w_perp‖ • e₁ := by
      simp only [e₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hwp), one_smul, w_perp]; abel
    rw [hw_decomp, map_add, map_smul, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]; simp

/-- **Section 3.6–3.7 (`ss:initial`, eq. `43`, `unitbound`)**: any injective, norm-ordered,
0-skeleton balanced solution `r : Fin V → ℝ³` (`V ≥ 2`) to a shadowing system `sys` can be
transformed by positive scaling and an orthogonal linear isometry `T` into a solution `r'`
satisfying the initial conditions (`43`), balance (`s3`), shadowing (`s2`), norm antitonicity,
injectivity, and `|(r' i) k| < 1` for all `i > 0` and `k ∈ {0, 1, 2}` (`unitbound`). -/
theorem exists_normalized_3D_solution {V : ℕ} (hV : 2 ≤ V) (sys : ShadowingSystem V)
    {r : Fin V → EuclideanSpace ℝ (Fin 3)}
    (hinj : Function.Injective r) (hanti : Antitone (fun i ↦ ‖r i‖))
    (hbal : IsZeroSkeletonBalanced r) (hsat : SatisfiesShadowingSystem sys r) :
    ∃ r' : Fin V → EuclideanSpace ℝ (Fin 3),
      HasInitialConditions3D hV r' ∧
      IsZeroSkeletonBalanced r' ∧
      SatisfiesShadowingSystem sys r' ∧
      Antitone (fun i ↦ ‖r' i‖) ∧
      Function.Injective r' ∧
      ∀ i : Fin V, 0 < i.val → ∀ k : Fin 3, |(r' i).ofLp k| < 1 := by
  have hstrict : ∀ i : Fin V, 0 < i.val → ‖r i‖ < ‖r ⟨0, by omega⟩‖ := fun i hi ↦ by
    have hne : r i ≠ r (sys.parent i) := fun h ↦ by
      have heq := congrArg Fin.val (hinj h); have hlt := sys.parent_lt i hi; omega
    exact lt_of_lt_of_le (norm_lt_of_weakVertexShadows hne (hsat i hi))
      (hanti (show (⟨0, by omega⟩ : Fin V) ≤ sys.parent i from Nat.zero_le _))
  have hr0_pos : 0 < ‖r ⟨0, by omega⟩‖ :=
    lt_of_le_of_lt (norm_nonneg _) (hstrict ⟨1, by omega⟩ (by simp))
  let c : ℝ := (‖r ⟨0, by omega⟩‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hr0_pos
  have hu_norm : ‖c • r ⟨0, by omega⟩‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hr0_pos.ne']
  obtain ⟨T, hTu, hTw⟩ :=
    exists_linearIsometryEquiv_3D_align (c • r ⟨0, by omega⟩) (c • r ⟨1, by omega⟩) hu_norm
  let r' : Fin V → EuclideanSpace ℝ (Fin 3) := fun i ↦ T (c • r i)
  have hr'_norm : ∀ i : Fin V, ‖r' i‖ = c * ‖r i‖ := fun i ↦ by
    simp [r', norm_smul, Real.norm_of_nonneg hc_pos.le]
  refine ⟨r', ⟨hTu, hTw⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isZeroSkeletonBalanced_iff] at hbal ⊢
    simp only [r', ← map_sum, ← Finset.smul_sum, hbal, smul_zero, map_zero]
  · intro i hi
    rw [weakVertexShadows_iff]
    have hinner : ⟪r' i - r' (sys.parent i), r' i⟫ =
        c ^ 2 * ⟪r i - r (sys.parent i), r i⟫ := by
      simp only [r', ← map_sub, LinearIsometryEquiv.inner_map_map, ← smul_sub,
        real_inner_smul_left, real_inner_smul_right, sq, mul_assoc]
    rw [hinner]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (hsat i hi)
  · intro i j hij
    dsimp only; rw [hr'_norm i, hr'_norm j]
    exact mul_le_mul_of_nonneg_left (hanti hij) hc_pos.le
  · exact fun i j hij ↦ hinj (smul_right_injective _ hc_pos.ne' (T.injective hij))
  · intro i hi k
    have hcoord : |(r' i).ofLp k| ≤ ‖r' i‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (r' i) k
    have hlt : ‖r' i‖ < 1 := by
      rw [hr'_norm i]
      calc c * ‖r i‖ < c * ‖r ⟨0, by omega⟩‖ := mul_lt_mul_of_pos_left (hstrict i hi) hc_pos
        _ = 1 := inv_mul_cancel₀ hr0_pos.ne'
    exact lt_of_le_of_lt hcoord hlt

/-- Combined Section 3 reduction in `ℝ³`: any mono-unstable 0-skeleton polytope in `ℝ³` with
`V ≥ 2` vertices yields a shadowing system `sys : ShadowingSystem V` and a normalized 3D vector
configuration `r'` satisfying `(s2)`, `(s3)`, `(43)`, and `(unitbound)`. -/
theorem exists_normalized_3D_shadowingSystem_of_isMonoUnstable
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolytope P)
    {V : ℕ} (hV : 2 ≤ V) (p : Fin V ≃ P.extremePoints ℝ)
    (hmono : IsMonoUnstable P (zeroSkeletonCentroid P)) :
    ∃ (sys : ShadowingSystem V) (r' : Fin V → EuclideanSpace ℝ (Fin 3)),
      HasInitialConditions3D hV r' ∧
      IsZeroSkeletonBalanced r' ∧
      SatisfiesShadowingSystem sys r' ∧
      Antitone (fun i ↦ ‖r' i‖) ∧
      Function.Injective r' ∧
      ∀ i : Fin V, 0 < i.val → ∀ k : Fin 3, |(r' i).ofLp k| < 1 := by
  obtain ⟨_, sys, hanti, hinj, _, hsat, _, hbal⟩ :=
    exists_shadowingSystem_of_isMonoUnstable hP hV p hmono
  obtain ⟨r', hinit, hbal', hsat', hanti', hinj', hunit⟩ :=
    exists_normalized_3D_solution hV sys hinj hanti (hbal rfl) hsat
  exact ⟨sys, r', hinit, hbal', hsat', hanti', hinj', hunit⟩

/-- 3D normalized nonexistence criterion: if no shadowing system `sys` on `V ≥ 2` vertices admits a
normalized 3D solution satisfying `(43)`, `(s3)`, `(s2)`, norm antitonicity, injectivity, and
`(unitbound)`, then no convex polytope in `ℝ³` with `V` vertices is mono-unstable for its
0-skeleton centroid. -/
theorem not_isMonoUnstable_zeroSkeleton_3D_of_forall_unsolvable {V : ℕ} (hV : 2 ≤ V)
    (hunsolv : ∀ sys : ShadowingSystem V, ¬ ∃ r : Fin V → EuclideanSpace ℝ (Fin 3),
      HasInitialConditions3D hV r ∧ IsZeroSkeletonBalanced r ∧
      SatisfiesShadowingSystem sys r ∧ Antitone (fun i ↦ ‖r i‖) ∧
      Function.Injective r ∧ ∀ i : Fin V, 0 < i.val → ∀ k : Fin 3, |(r i).ofLp k| < 1)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolytope P)
    (hcard : (P.extremePoints ℝ).ncard = V) :
    ¬ IsMonoUnstable P (zeroSkeletonCentroid P) := fun hmono ↦ by
  obtain ⟨sys, r', h⟩ :=
    exists_normalized_3D_shadowingSystem_of_isMonoUnstable hP hV (extremePointsEquivFin hP hcard)
      hmono
  exact hunsolv sys ⟨r', h⟩

end Normalization3D

end Papers.arxiv_2103_12769
