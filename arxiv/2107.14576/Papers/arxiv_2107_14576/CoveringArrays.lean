module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "On weight spectrum of
   linear codes", arXiv:2107.14576 (v1), https://arxiv.org/abs/2107.14576, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Basic
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Covering Arrays, Affine Subspace Face Intersections, and Extremal Face Counts

This module formalizes Section 5 of Vladimir N. Potapov, *On weight spectrum of linear codes*
(`arXiv:2107.14576v1`), under standard Lean axioms. We formalize `q`-ary covering arrays of
strength `t` over arbitrary alphabets (`IsCoveringArray`), bridge canonical hypercube faces
`Subcube ι` to vertex sets in `ι → ZMod 2` and additive translations `x + Γ`, characterize binary
covering arrays via `t`-dimensional hypercube faces, prove the uniform power-of-two intersection
law for an affine subspace against all translates of a hypercube face, establish the bijection
with `0`-containing intersecting `m`-faces and their `2 ^ m` intersecting translates, and determine
the exact number of `m`-dimensional faces intersecting the zero-offset extremal affine code
$M_{2m, 0} = \{(x, x + \bar{1}) : x \in Q_2^m\}$.

## Main declarations

* `Papers.arxiv_2107_14576.IsCoveringArray`,
  `Papers.arxiv_2107_14576.isCoveringArray_zmodTwo_iff_subcube`:
  `q`-ary covering array of strength `t` and binary hypercube-face characterization.
* `Papers.arxiv_2107_14576.subcubeZModTwoVerts`, `Papers.arxiv_2107_14576.vaddSubcube`:
  realization of a hypercube face `c : Subcube ι` in `ι → ZMod 2` and translation `x + Γ`.
* `Papers.arxiv_2107_14576.subcubeDirection`,
  `Papers.arxiv_2107_14576.ncard_inter_vaddSubcube_eq_zero_or_two_pow_finrank`,
  `Papers.arxiv_2107_14576.exists_ncard_inter_vaddSubcube_eq_zero_or_two_pow`,
  `Papers.arxiv_2107_14576.ncard_inter_vaddSubcube_le_one_of_ncard_eq_one`:
  uniform `{0, 2 ^ s}` intersection cardinality of an affine subspace with translates `x + Γ`.
* `Papers.arxiv_2107_14576.zeroOffsetExtremalSet`,
  `Papers.arxiv_2107_14576.zeroOffsetAffineSubspace`,
  `Papers.arxiv_2107_14576.zeroContainingFaceEquiv`,
  `Papers.arxiv_2107_14576.ncard_zeroOffsetExtremalSet_inter_of_zero_mem`,
  `Papers.arxiv_2107_14576.card_zeroContainingFaces_inter_zeroOffsetExtremalSet`,
  `Papers.arxiv_2107_14576.card_vaddSubcube_inter_zeroOffsetExtremalSet`:
  extremal affine code $M_{2m, 0}$, bijection with `0`-containing intersecting `m`-faces,
  singleton intersection, and `2 ^ m` intersecting translates per `0`-containing face.
* `Papers.arxiv_2107_14576.two_pow_le_card_faces_inter_zeroOffsetExtremalSet`,
  `Papers.arxiv_2107_14576.card_faces_freeFinset_inter_zeroOffsetExtremalSet`,
  `Papers.arxiv_2107_14576.two_pow_lt_card_faces_inter_zeroOffsetExtremalSet`,
  `Papers.arxiv_2107_14576.card_faces_inter_zeroOffsetExtremalSet_zero`,
  `Papers.arxiv_2107_14576.card_faces_inter_zeroOffsetExtremalSet_one`:
  lower bound $2^{2m}$, exact fiber counts, strict bound $> 2^{2m}$ for $m \ge 2$ ($n \ge 4$),
  and equality $2^{2m}$ at $m \in \{0, 1\}$ ($n \in \{0, 2\}$).

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2107.14576v1`):
* `main.tex:412-418`: `IsCoveringArray`, `isCoveringArray_zmodTwo_iff_subcube`,
  `isCoveringArray_univ`, `not_isCoveringArray_singleton_of_lt_card`.
* `` (`main.tex:427-431`):
  `ncard_inter_vaddSubcube_eq_zero_or_two_pow_finrank`,
  `exists_ncard_inter_vaddSubcube_eq_zero_or_two_pow`,
  `ncard_inter_vaddSubcube_le_one_of_ncard_eq_one`.
* `` (`main.tex:433-444`):
  `zeroContainingFaceEquiv`, `zeroOffsetExtremalSet_inter_eq_singleton_of_zero_mem`,
  `ncard_zeroOffsetExtremalSet_inter_of_zero_mem`,
  `ncard_zeroOffsetExtremalSet_inter_vaddSubcube_le_one`,
  `card_zeroContainingFaces_inter_zeroOffsetExtremalSet`,
  `card_vaddSubcube_inter_zeroOffsetExtremalSet`,
  `two_pow_le_card_faces_inter_zeroOffsetExtremalSet`,
  `two_pow_lt_card_faces_inter_zeroOffsetExtremalSet`,
  `card_faces_inter_zeroOffsetExtremalSet_zero`, `card_faces_inter_zeroOffsetExtremalSet_one`,
  `card_faces_inter_zeroOffsetExtremalSet_eq_two_pow_iff`.

## Formalization Notes

In `` (`main.tex:433-437`, `arXiv:2107.14576v1`), strict inequality $> 2^n$ for the
number of $\frac{n}{2}$-dimensional faces intersecting $M_{n, 0}$ holds for all even $n = 2m \ge 4$
(`m ≥ 2`), whereas at $m = 0$ ($n = 0$) and $m = 1$ ($n = 2$) the count equals $2^n$ (`1` and `4`).
-/

public section

namespace Papers.arxiv_2107_14576

open scoped Pointwise

/-! ### Hypercube Face Bridge and Covering Arrays -/

section SubcubeBridge

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have hcast : (z.val : ZMod 2) = z := ZMod.natCast_zmod_val z
  rcases (by omega : z.val = 0 ∨ z.val = 1) with h0 | h1
  · exact Or.inl (by rw [← hcast, h0, Nat.cast_zero])
  · exact Or.inr (by rw [← hcast, h1, Nat.cast_one])

private lemma one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := by
  change ((1 + 1 : ℕ) : ZMod 2) = 0
  exact ZMod.natCast_self 2

private lemma ite_beq_one_zmod_two (z : ZMod 2) :
    (if (z == 1) then (1 : ZMod 2) else 0) = z := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> simp

private lemma beq_one_ite_zmod_two (b : Bool) :
    ((if b then (1 : ZMod 2) else 0) == 1) = b := by
  cases b <;> simp

private lemma ite_xor_beq_one_zmod_two (b : Bool) (z : ZMod 2) :
    (if (b ^^ (z == 1)) then (1 : ZMod 2) else 0) = z + (if b then 1 else 0) := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> cases b <;> simp [one_add_one_zmod_two]

private lemma xor_beq_one_zero (b : Bool) : (b ^^ ((0 : ZMod 2) == 1)) = b := by
  cases b <;> simp

private lemma xor_beq_one_add (b : Bool) (x y : ZMod 2) :
    ((b ^^ (y == 1)) ^^ (x == 1)) = (b ^^ ((x + y) == 1)) := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> cases b <;> simp [one_add_one_zmod_two]

private lemma xor_beq_one_self (b : Bool) (x : ZMod 2) :
    ((b ^^ (x == 1)) ^^ (x == 1)) = b := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> cases b <;> simp

private lemma zmod_two_eq_zero_of_ne_one {z : ZMod 2} (h : z ≠ 1) : z = 0 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · rfl
  · exact (h rfl).elim

/-- Coordinatewise equivalence between `ι → Bool` and `ι → ZMod 2` sending `true` to `1`. -/
@[expose] def piBoolEquivPiZModTwo (ι : Type*) : (ι → Bool) ≃ (ι → ZMod 2) where
  toFun y i := if y i then 1 else 0
  invFun x i := x i == 1
  left_inv y := funext fun i ↦ by by_cases hy : y i = true <;> simp [hy]
  right_inv x := funext fun i ↦ by
    have hlt : (x i).val < 2 := ZMod.val_lt (x i)
    rcases (by omega : (x i).val = 0 ∨ (x i).val = 1) with h | h
    · have hx : x i = 0 := by rw [← ZMod.natCast_zmod_val (x i), h, Nat.cast_zero]
      simp [hx]
    · have hx : x i = 1 := by rw [← ZMod.natCast_zmod_val (x i), h, Nat.cast_one]
      simp [hx]

@[simp, grind =]
theorem piBoolEquivPiZModTwo_apply {ι : Type*} (y : ι → Bool) (i : ι) :
    piBoolEquivPiZModTwo ι y i = if y i then 1 else 0 := rfl

@[simp, grind =]
theorem piBoolEquivPiZModTwo_symm_apply {ι : Type*} (x : ι → ZMod 2) (i : ι) :
    (piBoolEquivPiZModTwo ι).symm x i = (x i == 1) := rfl

/-- The set of binary vectors in `ι → ZMod 2` belonging to a hypercube face `c : Subcube ι`, where
`some true` fixes a coordinate to `1`, `some false` fixes it to `0`, and `none` leaves it free. -/
@[expose] def subcubeZModTwoVerts {ι : Type*} (c : Subcube ι) : Set (ι → ZMod 2) :=
  {x | ∀ i b, c i = some b → x i = if b then 1 else 0}

/-- Definitional unfolding of `subcubeZModTwoVerts`. -/
theorem subcubeZModTwoVerts_def {ι : Type*} (c : Subcube ι) :
    subcubeZModTwoVerts c = {x | ∀ i b, c i = some b → x i = if b then 1 else 0} := rfl

@[simp, grind =]
theorem mem_subcubeZModTwoVerts_iff {ι : Type*} {c : Subcube ι} {x : ι → ZMod 2} :
    x ∈ subcubeZModTwoVerts c ↔ ∀ i b, c i = some b → x i = if b then 1 else 0 := Iff.rfl

/-- Constructive decidability of membership in `subcubeZModTwoVerts c` over a finite coordinate
type. -/
instance instDecidableMemSubcubeZModTwoVerts {ι : Type*} [Fintype ι] (c : Subcube ι)
    (x : ι → ZMod 2) : Decidable (x ∈ subcubeZModTwoVerts c) :=
  decidable_of_iff (∀ i b, c i = some b → x i = if b then 1 else 0)
    mem_subcubeZModTwoVerts_iff.symm

/-- `subcubeZModTwoVerts c` corresponds under `piBoolEquivPiZModTwo` to `c.verts`. -/
theorem mem_verts_symm_iff_mem_subcubeZModTwoVerts {ι : Type*} {c : Subcube ι} {x : ι → ZMod 2} :
    (piBoolEquivPiZModTwo ι).symm x ∈ c.verts ↔ x ∈ subcubeZModTwoVerts c := by
  simp only [Subcube.mem_verts_iff, piBoolEquivPiZModTwo_symm_apply, mem_subcubeZModTwoVerts_iff]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by rw [← ite_beq_one_zmod_two (x i), h], fun h ↦ by rw [h, beq_one_ite_zmod_two]⟩

/-- The image of `c.verts` under `piBoolEquivPiZModTwo ι` equals `subcubeZModTwoVerts c`. -/
@[simp]
theorem image_piBoolEquivPiZModTwo_verts {ι : Type*} (c : Subcube ι) :
    piBoolEquivPiZModTwo ι '' c.verts = subcubeZModTwoVerts c := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(piBoolEquivPiZModTwo ι).symm x,
    mem_verts_symm_iff_mem_subcubeZModTwoVerts.mpr hx,
    (piBoolEquivPiZModTwo ι).apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  rw [← mem_verts_symm_iff_mem_subcubeZModTwoVerts, Equiv.symm_apply_apply]
  exact hy

/-- Every hypercube face `c : Subcube ι` has a nonempty set of binary vertices in `ι → ZMod 2`. -/
theorem subcubeZModTwoVerts_nonempty {ι : Type*} (c : Subcube ι) :
    (subcubeZModTwoVerts c).Nonempty := by
  rw [← image_piBoolEquivPiZModTwo_verts]
  exact c.verts_nonempty.image _

/-- A finite-dimensional face `c : Subcube ι` contains `2 ^ c.dim` vertices in `ι → ZMod 2`. -/
theorem ncard_subcubeZModTwoVerts {ι : Type*} {c : Subcube ι} (hc : c.IsFiniteDim) :
    (subcubeZModTwoVerts c).ncard = 2 ^ c.dim := by
  rw [← image_piBoolEquivPiZModTwo_verts,
    Set.ncard_image_of_injective _ (piBoolEquivPiZModTwo ι).injective, hc.ncard_verts]

/-- Two hypercube faces containing `0` with the same free-coordinate set are equal, since every
fixed coordinate of a `0`-containing face must be `some false`. -/
theorem eq_of_zero_mem_subcubeZModTwoVerts_of_freeSet_eq {ι : Type*} {c₁ c₂ : Subcube ι}
    (h₁ : (0 : ι → ZMod 2) ∈ subcubeZModTwoVerts c₁)
    (h₂ : (0 : ι → ZMod 2) ∈ subcubeZModTwoVerts c₂)
    (hfree : c₁.freeSet = c₂.freeSet) : c₁ = c₂ := by
  refine Subcube.ext fun i ↦ ?_
  have hiff : c₁ i = none ↔ c₂ i = none := by
    simpa [Subcube.mem_freeSet_iff] using Set.ext_iff.mp hfree i
  cases hc₁ : c₁ i with
  | none => exact (hiff.mp hc₁).symm
  | some b₁ =>
    cases hc₂ : c₂ i with
    | none => exact absurd (hiff.mpr hc₂) (by simp [hc₁])
    | some b₂ =>
      have hb₁ : (0 : ZMod 2) = if b₁ then 1 else 0 := h₁ i b₁ hc₁
      have hb₂ : (0 : ZMod 2) = if b₂ then 1 else 0 := h₂ i b₂ hc₂
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hb₂ zero_ne_one
      · exact absurd hb₁ zero_ne_one
      · rfl

/-- A subset `C ⊆ (ι → α)` is a `q`-ary covering array of strength `t` if for every word
`v : ι → α` and every `t`-element coordinate subset `σ`, there exists `u ∈ C` agreeing with `v`
outside `σ`. -/
@[expose] def IsCoveringArray {ι α : Type*} (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∀ (v : ι → α) (σ : Finset ι), σ.card = t → ∃ u ∈ C, ∀ i ∉ σ, u i = v i

/-- Definitional unfolding of `IsCoveringArray`. -/
theorem isCoveringArray_def {ι α : Type*} (C : Set (ι → α)) (t : ℕ) :
    IsCoveringArray C t =
      ∀ (v : ι → α) (σ : Finset ι), σ.card = t → ∃ u ∈ C, ∀ i ∉ σ, u i = v i := rfl

@[simp, grind =]
theorem isCoveringArray_iff {ι α : Type*} {C : Set (ι → α)} {t : ℕ} :
    IsCoveringArray C t ↔
      ∀ (v : ι → α) (σ : Finset ι), σ.card = t → ∃ u ∈ C, ∀ i ∉ σ, u i = v i :=
  Iff.rfl

/-- The full `q`-ary hypercube `Set.univ` is a covering array of every strength `t`. -/
theorem isCoveringArray_univ (ι α : Type*) (t : ℕ) :
    IsCoveringArray (Set.univ : Set (ι → α)) t :=
  fun v _ _ ↦ ⟨v, Set.mem_univ v, fun _ _ ↦ rfl⟩

/-- Over a nontrivial alphabet, no singleton subset of `ι → α` is a covering array of strength
strictly less than `Fintype.card ι`. -/
theorem not_isCoveringArray_singleton_of_lt_card {ι α : Type*} [Fintype ι] [Nontrivial α]
    (x₀ : ι → α) {t : ℕ} (ht : t < Fintype.card ι) :
    ¬ IsCoveringArray ({x₀} : Set (ι → α)) t := by
  classical
  intro hC
  have hne : ((Finset.univ : Finset ι).powersetCard t).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ]
    exact ht.le
  obtain ⟨σ, hσ⟩ := hne
  have hcard : σ.card = t := (Finset.mem_powersetCard.mp hσ).2
  have hsdiff : ((Finset.univ : Finset ι) \ σ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ,
      hcard]
    omega
  obtain ⟨i₀, hi₀⟩ := hsdiff
  have hi₀_notMem : i₀ ∉ σ := (Finset.mem_sdiff.mp hi₀).2
  obtain ⟨a, ha⟩ := exists_ne (x₀ i₀)
  obtain ⟨u, hu, huv⟩ := hC (fun _ ↦ a) σ hcard
  rw [Set.mem_singleton_iff] at hu
  subst hu
  exact ha (huv i₀ hi₀_notMem).symm

/-- Over a finite coordinate set `ι`, a binary subset `C ⊆ (ι → ZMod 2)` is a covering array of
strength `t` if and only if every `t`-dimensional face of the hypercube intersects `C`. -/
theorem isCoveringArray_zmodTwo_iff_subcube {ι : Type*} [Finite ι]
    {C : Set (ι → ZMod 2)} {t : ℕ} :
    IsCoveringArray C t ↔
      ∀ c : Subcube ι, c.dim = t → (C ∩ subcubeZModTwoVerts c).Nonempty := by
  constructor
  · intro hC c hc
    have hfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
    obtain ⟨v, hv⟩ := subcubeZModTwoVerts_nonempty c
    obtain ⟨u, huC, huv⟩ := hC v hfin.freeFinset (hfin.card_freeFinset.trans hc)
    refine ⟨u, huC, fun i b hci ↦ ?_⟩
    have hi : i ∉ hfin.freeFinset := by simp [Subcube.mem_freeFinset_iff, hci]
    exact (huv i hi).trans (hv i b hci)
  · intro hC v σ hσ
    let c := Subcube.ofVertexFinset ((piBoolEquivPiZModTwo ι).symm v) σ
    obtain ⟨u, huC, huc⟩ := hC c ((Subcube.dim_ofVertexFinset _ σ).trans hσ)
    refine ⟨u, huC, fun i hi ↦ ?_⟩
    have hci : c i = some (v i == 1) := by
      simpa [c] using Subcube.ofVertexFinset_apply_of_notMem
        (x := (piBoolEquivPiZModTwo ι).symm v) hi
    exact (huc i (v i == 1) hci).trans (ite_beq_one_zmod_two (v i))

/-- Additive translation `x + Γ` of a hypercube face `c : Subcube ι` by `x : ι → ZMod 2`, flipping
fixed coordinates where `x i = 1` and preserving free coordinates (`none`). -/
@[expose] def vaddSubcube {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) : Subcube ι :=
  ⟨fun i ↦ (c i).map fun b ↦ b ^^ (x i == 1)⟩

/-- Definitional unfolding of `vaddSubcube`. -/
theorem vaddSubcube_def {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) :
    vaddSubcube x c = ⟨fun i ↦ (c i).map fun b ↦ b ^^ (x i == 1)⟩ := rfl

@[simp, grind =]
theorem vaddSubcube_apply {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) (i : ι) :
    vaddSubcube x c i = (c i).map fun b ↦ b ^^ (x i == 1) := rfl

@[simp]
theorem vaddSubcube_zero {ι : Type*} (c : Subcube ι) : vaddSubcube 0 c = c := by
  refine Subcube.ext fun i ↦ ?_
  rw [vaddSubcube_apply, Pi.zero_apply]
  cases c i
  · rfl
  · exact congrArg some (xor_beq_one_zero _)

/-- Translating a hypercube face by `x + y` equals translating successively by `y` and `x`. -/
theorem vaddSubcube_add {ι : Type*} (x y : ι → ZMod 2) (c : Subcube ι) :
    vaddSubcube (x + y) c = vaddSubcube x (vaddSubcube y c) := by
  refine Subcube.ext fun i ↦ ?_
  simp only [vaddSubcube_apply, Pi.add_apply]
  cases c i
  · rfl
  · exact congrArg some (xor_beq_one_add _ _ _).symm

@[simp]
theorem vaddSubcube_vaddSubcube_self {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) :
    vaddSubcube x (vaddSubcube x c) = c := by
  refine Subcube.ext fun i ↦ ?_
  simp only [vaddSubcube_apply]
  cases c i
  · rfl
  · exact congrArg some (xor_beq_one_self _ _)

/-- Translating a hypercube face by `x` preserves its set of free coordinates. -/
@[simp]
theorem freeSet_vaddSubcube {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) :
    (vaddSubcube x c).freeSet = c.freeSet := by
  ext i
  simp [Subcube.mem_freeSet_iff]

/-- A face `c` is an additive translate `vaddSubcube x c₀` of `c₀` if and only if `c` and `c₀`
have the same set of free coordinates. -/
theorem exists_eq_vaddSubcube_iff_freeSet_eq {ι : Type*} {c c₀ : Subcube ι} :
    (∃ x : ι → ZMod 2, c = vaddSubcube x c₀) ↔ c.freeSet = c₀.freeSet := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ freeSet_vaddSubcube x c₀, fun hfree ↦ ?_⟩
  refine ⟨fun i ↦ match c i, c₀ i with
    | some b₁, some b₀ => if (b₁ ^^ b₀) then 1 else 0
    | _, _ => 0, Subcube.ext fun i ↦ ?_⟩
  have hiff : c i = none ↔ c₀ i = none := by
    simpa [Subcube.mem_freeSet_iff] using Set.ext_iff.mp hfree i
  rw [vaddSubcube_apply]
  cases hc : c i with
  | none => simp [hiff.mp hc]
  | some b₁ =>
    cases hc₀ : c₀ i with
    | none => exact absurd (hiff.mpr hc₀) (by simp [hc])
    | some b₀ =>
      simp only [Option.map_some, Option.some.injEq, beq_one_ite_zmod_two]
      cases b₁ <;> cases b₀ <;> rfl

/-- Translating a hypercube face by `x` preserves its combinatorial dimension. -/
@[simp]
theorem dim_vaddSubcube {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) :
    (vaddSubcube x c).dim = c.dim := by
  rw [Subcube.dim_def, Subcube.dim_def, freeSet_vaddSubcube]

/-- The binary vertex set of `vaddSubcube x c` is the pointwise translate
`x +ᵥ subcubeZModTwoVerts c`. -/
@[simp]
theorem subcubeZModTwoVerts_vaddSubcube {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) :
    subcubeZModTwoVerts (vaddSubcube x c) = x +ᵥ subcubeZModTwoVerts c := by
  ext z
  simp only [mem_subcubeZModTwoVerts_iff, vaddSubcube_apply, Option.map_eq_some_iff,
    Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun hz ↦ ⟨z - x, fun i b hci ↦ ?_, add_sub_cancel x z⟩, ?_⟩
  · have hzi := hz i (b ^^ (x i == 1)) ⟨b, hci, rfl⟩
    rw [ite_xor_beq_one_zmod_two] at hzi
    exact sub_eq_of_eq_add' hzi
  · rintro ⟨y, hy, rfl⟩ i _ ⟨b, hci, rfl⟩
    rw [Pi.add_apply, ite_xor_beq_one_zmod_two, hy i b hci]

/-- If `0 ∈ subcubeZModTwoVerts c` and `z ∈ subcubeZModTwoVerts (vaddSubcube x c)`, then
translating `c` by `z` produces the same face as translating `c` by `x`. -/
theorem vaddSubcube_eq_of_zero_mem_of_mem_vaddSubcube {ι : Type*} {c : Subcube ι}
    {x z : ι → ZMod 2} (h0 : (0 : ι → ZMod 2) ∈ subcubeZModTwoVerts c)
    (hz : z ∈ subcubeZModTwoVerts (vaddSubcube x c)) :
    vaddSubcube z c = vaddSubcube x c := by
  rw [subcubeZModTwoVerts_vaddSubcube] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hwc : vaddSubcube w c = c := by
    refine Subcube.ext fun i ↦ ?_
    rw [vaddSubcube_apply]
    cases hci : c i with
    | none => rfl
    | some b =>
      have hwi : w i = 0 := (hw i b hci).trans (h0 i b hci).symm
      rw [hwi]
      exact congrArg some (xor_beq_one_zero b)
  change vaddSubcube (x + w) c = vaddSubcube x c
  rw [vaddSubcube_add, hwc]

end SubcubeBridge

/-! ### Direction Subspace of a Face and Intersection with Affine Subspaces -/

section AffineIntersection

/-- Linear direction code of `c : Subcube ι`, consisting of vectors vanishing off `c.freeSet`. -/
@[expose] def subcubeDirection {ι : Type*} (c : Subcube ι) : TauCeti.LinearCode (ZMod 2) ι where
  carrier := {w | ∀ i, c i ≠ none → w i = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  smul_mem' _ {u} hu i hi := by simp [hu i hi]

/-- Definitional unfolding of the carrier of `subcubeDirection`. -/
theorem subcubeDirection_carrier {ι : Type*} (c : Subcube ι) :
    (subcubeDirection c).carrier = {w | ∀ i, c i ≠ none → w i = 0} := rfl

@[simp, grind =]
theorem mem_subcubeDirection_iff {ι : Type*} {c : Subcube ι} {w : ι → ZMod 2} :
    w ∈ subcubeDirection c ↔ ∀ i, c i ≠ none → w i = 0 := Iff.rfl

@[simp]
theorem subcubeDirection_vaddSubcube {ι : Type*} (x : ι → ZMod 2) (c : Subcube ι) :
    subcubeDirection (vaddSubcube x c) = subcubeDirection c := by
  ext w
  simp [mem_subcubeDirection_iff]

/-- Relative to any vertex `y ∈ subcubeZModTwoVerts c`, `subcubeZModTwoVerts c` is the coset
`y +ᵥ subcubeDirection c`. -/
theorem subcubeZModTwoVerts_eq_vadd_subcubeDirection {ι : Type*} {c : Subcube ι} {y : ι → ZMod 2}
    (hy : y ∈ subcubeZModTwoVerts c) :
    subcubeZModTwoVerts c = y +ᵥ (subcubeDirection c : Set (ι → ZMod 2)) := by
  ext z
  simp only [Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe, mem_subcubeDirection_iff,
    mem_subcubeZModTwoVerts_iff]
  refine ⟨fun hz ↦ ⟨z - y, fun i hi ↦ ?_, add_sub_cancel y z⟩, ?_⟩
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
    simp [hz i b hb, hy i b hb]
  · rintro ⟨w, hw, rfl⟩ i b hci
    simp [hy i b hci, hw i (by simp [hci])]

private lemma ncard_submodule_zmod_two {ι : Type*} [Finite ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    (U : Set (ι → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) U := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype U := Fintype.ofFinite U
  rw [← Nat.card_coe_set_eq]
  change Nat.card U = 2 ^ Module.finrank (ZMod 2) U
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card 2]

/-- Explicit dimension form of the affine-face intersection law: over a finite coordinate type `ι`,
for any affine subspace `C` of `ι → ZMod 2`, any face `c : Subcube ι`, and any `x : ι → ZMod 2`,
the intersection of `C` with `x + c` either is empty or has cardinality
`2 ^ Module.finrank (ZMod 2) ↥(C.direction ⊓ subcubeDirection c)`. -/
theorem ncard_inter_vaddSubcube_eq_zero_or_two_pow_finrank {ι : Type*} [Finite ι]
    (C : AffineSubspace (ZMod 2) (ι → ZMod 2)) (c : Subcube ι) (x : ι → ZMod 2) :
    ((C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts (vaddSubcube x c)).ncard = 0 ∨
      ((C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts (vaddSubcube x c)).ncard =
        2 ^ Module.finrank (ZMod 2) ↥(C.direction ⊓ subcubeDirection c) := by
  set I := (C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts (vaddSubcube x c)
  by_cases hI : I.Nonempty
  · right
    obtain ⟨z, hzC, hzc⟩ := hI
    have hcoset :
        I = (z + ·) '' ((C.direction ⊓ subcubeDirection c : Submodule (ZMod 2) (ι → ZMod 2)) :
          Set (ι → ZMod 2)) := by
      have hverts := subcubeZModTwoVerts_eq_vadd_subcubeDirection hzc
      rw [subcubeDirection_vaddSubcube] at hverts
      ext w
      simp only [I, Set.mem_inter_iff, hverts, Set.mem_vadd_set, vadd_eq_add, Set.mem_image,
        SetLike.mem_coe, Submodule.mem_inf]
      refine ⟨fun ⟨hwC, u, hu, hwu⟩ ↦ ⟨u, ⟨?_, hu⟩, hwu⟩, fun ⟨u, ⟨huC, huc⟩, hwu⟩ ↦
        ⟨?_, u, huc, hwu⟩⟩
      · subst hwu
        have hsub := (AffineSubspace.vsub_right_mem_direction_iff_mem hzC (z + u)).mpr hwC
        simpa [vsub_eq_sub] using hsub
      · subst hwu
        have hsub : (z + u) -ᵥ z ∈ C.direction := by simpa [vsub_eq_sub] using huC
        exact (AffineSubspace.vsub_right_mem_direction_iff_mem hzC (z + u)).mp hsub
    rw [hcoset, Set.ncard_image_of_injective _ (add_right_injective z), ncard_submodule_zmod_two]
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hI, Set.ncard_empty]

/-- Over a finite coordinate type `ι`, for any affine subspace `C` of `ι → ZMod 2` and any
hypercube face `c : Subcube ι`, there exists `s : ℕ` independent of `x` such that every translate
`vaddSubcube x c` intersects `C` in either `0` or `2 ^ s` elements. -/
theorem exists_ncard_inter_vaddSubcube_eq_zero_or_two_pow {ι : Type*} [Finite ι]
    (C : AffineSubspace (ZMod 2) (ι → ZMod 2)) (c : Subcube ι) :
    ∃ s : ℕ, ∀ x : ι → ZMod 2,
      ((C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts (vaddSubcube x c)).ncard = 0 ∨
        ((C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts (vaddSubcube x c)).ncard = 2 ^ s :=
  ⟨Module.finrank (ZMod 2) ↥(C.direction ⊓ subcubeDirection c),
    ncard_inter_vaddSubcube_eq_zero_or_two_pow_finrank C c⟩

/-- When a face `c` meets an affine subspace `C` in a single point (`2 ^ 0`), every translate
`vaddSubcube x c` meets `C` in at most `1` point. -/
theorem ncard_inter_vaddSubcube_le_one_of_ncard_eq_one {ι : Type*} [Finite ι]
    {C : AffineSubspace (ZMod 2) (ι → ZMod 2)} {c : Subcube ι}
    (hc : ((C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts c).ncard = 1) (x : ι → ZMod 2) :
    ((C : Set (ι → ZMod 2)) ∩ subcubeZModTwoVerts (vaddSubcube x c)).ncard ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_ncard_inter_vaddSubcube_eq_zero_or_two_pow C c
  have hs0 := hs 0
  rw [vaddSubcube_zero, hc] at hs0
  rcases hs0 with h0 | h1 <;> rcases hs x with hx0 | hxs <;> omega

end AffineIntersection

/-! ### Extremal Affine Set $M_{2m, 0}$ and Exact Intersecting Face Count -/

section ZeroOffsetExtremal

/-- The zero-offset extremal set $M_{2m, 0} = \{(x, x + \bar{1}) : x \in Q_2^m\}$ in
`Fin m ⊕ Fin m → ZMod 2`. -/
@[expose] def zeroOffsetExtremalSet (m : ℕ) : Set (Fin m ⊕ Fin m → ZMod 2) :=
  {y | ∃ x : Fin m → ZMod 2, y = Sum.elim x (x + 1)}

/-- Definitional unfolding of `zeroOffsetExtremalSet`. -/
theorem zeroOffsetExtremalSet_def (m : ℕ) :
    zeroOffsetExtremalSet m = {y | ∃ x : Fin m → ZMod 2, y = Sum.elim x (x + 1)} := rfl

@[simp, grind =]
theorem mem_zeroOffsetExtremalSet_iff {m : ℕ} {y : Fin m ⊕ Fin m → ZMod 2} :
    y ∈ zeroOffsetExtremalSet m ↔ ∃ x : Fin m → ZMod 2, y = Sum.elim x (x + 1) := Iff.rfl

/-- Coordinatewise characterization of `zeroOffsetExtremalSet m`: every right-half coordinate
equals the corresponding left-half coordinate plus `1`. -/
theorem mem_zeroOffsetExtremalSet_iff_inr_eq {m : ℕ} {y : Fin m ⊕ Fin m → ZMod 2} :
    y ∈ zeroOffsetExtremalSet m ↔ ∀ i : Fin m, y (Sum.inr i) = y (Sum.inl i) + 1 := by
  refine ⟨fun ⟨x, hy⟩ i ↦ hy ▸ rfl, fun hy ↦ ⟨fun i ↦ y (Sum.inl i), funext fun k ↦ ?_⟩⟩
  rcases k with i | i
  · rfl
  · exact hy i

/-- The cardinality of `zeroOffsetExtremalSet m` is `2 ^ m`. -/
theorem ncard_zeroOffsetExtremalSet (m : ℕ) : (zeroOffsetExtremalSet m).ncard = 2 ^ m := by
  have hrange : zeroOffsetExtremalSet m =
      Set.range fun x : Fin m → ZMod 2 ↦ Sum.elim x (x + 1) := by
    ext y
    simp [mem_zeroOffsetExtremalSet_iff, eq_comm]
  have hinj : Function.Injective (fun x : Fin m → ZMod 2 ↦ Sum.elim x (x + 1)) := fun x₁ x₂ h ↦
    funext fun i ↦ congrArg (fun f : Fin m ⊕ Fin m → ZMod 2 ↦ f (Sum.inl i)) h
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card 2, Fintype.card_fin]

/-- Diagonal linear code `{(x, x) : x ∈ Q_2^m}` directing `zeroOffsetAffineSubspace m`. -/
@[expose] def diagonalLinearCode (m : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin m ⊕ Fin m) where
  carrier := {w | ∀ i : Fin m, w (Sum.inr i) = w (Sum.inl i)}
  zero_mem' _ := rfl
  add_mem' {u v} hu hv i := by simp [hu i, hv i]
  smul_mem' _ {u} hu i := by simp [hu i]

/-- Realization of `zeroOffsetExtremalSet m` as an affine subspace of `Fin m ⊕ Fin m → ZMod 2`. -/
@[expose] def zeroOffsetAffineSubspace (m : ℕ) :
    AffineSubspace (ZMod 2) (Fin m ⊕ Fin m → ZMod 2) :=
  AffineSubspace.mk' (Sum.elim 0 1) (diagonalLinearCode m)

@[simp]
theorem coe_zeroOffsetAffineSubspace (m : ℕ) :
    (zeroOffsetAffineSubspace m : Set (Fin m ⊕ Fin m → ZMod 2)) = zeroOffsetExtremalSet m := by
  ext y
  rw [zeroOffsetAffineSubspace, AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    mem_zeroOffsetExtremalSet_iff_inr_eq]
  change (∀ i : Fin m, y (Sum.inr i) - 1 = y (Sum.inl i) - 0) ↔
    ∀ i : Fin m, y (Sum.inr i) = y (Sum.inl i) + 1
  refine forall_congr' fun i ↦ ?_
  rcases zmod_two_eq_zero_or_one (y (Sum.inr i)) with hr | hr <;>
    rcases zmod_two_eq_zero_or_one (y (Sum.inl i)) with hl | hl <;>
    simp [hr, hl, one_add_one_zmod_two, sub_eq_add_neg]

/-- Exact coordinatewise criterion for a face `c : Subcube (Fin m ⊕ Fin m)` to intersect
`zeroOffsetExtremalSet m`: no matched pair `(Sum.inl i, Sum.inr i)` is fixed to equal bits. -/
theorem nonempty_zeroOffsetExtremalSet_inter_subcube_iff {m : ℕ} (c : Subcube (Fin m ⊕ Fin m)) :
    (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty ↔
      ∀ (i : Fin m) (b : Bool), c (Sum.inl i) = some b → c (Sum.inr i) ≠ some b := by
  constructor
  · rintro ⟨y, hyM, hyc⟩ i b h₁ h₂
    have heq : y (Sum.inr i) = y (Sum.inl i) :=
      (hyc (Sum.inr i) b h₂).trans (hyc (Sum.inl i) b h₁).symm
    have hfalse := heq.symm.trans (mem_zeroOffsetExtremalSet_iff_inr_eq.mp hyM i)
    rcases zmod_two_eq_zero_or_one (y (Sum.inl i)) with hl | hl <;>
      simp [hl, one_add_one_zmod_two] at hfalse
  · intro h
    let x : Fin m → ZMod 2 := fun i ↦
      match c (Sum.inl i), c (Sum.inr i) with
      | some b, _ => if b then 1 else 0
      | none, some b => if b then 0 else 1
      | none, none => 0
    refine ⟨Sum.elim x (x + 1), ⟨x, rfl⟩, fun k b hck ↦ ?_⟩
    rcases k with i | i
    · dsimp [x]; rw [hck]
    · change x i + 1 = if b then 1 else 0
      dsimp [x]
      cases h₁ : c (Sum.inl i) with
      | none => rw [hck]; cases b <;> simp [one_add_one_zmod_two]
      | some b₁ =>
        have hne : some b ≠ some b₁ := hck ▸ h i b₁ h₁
        cases b <;> cases b₁ <;> simp_all [one_add_one_zmod_two]

/-- Constructive decidability of whether `c` intersects `zeroOffsetExtremalSet m`. -/
instance instDecidableNonemptyZeroOffsetInter (m : ℕ) (c : Subcube (Fin m ⊕ Fin m)) :
    Decidable (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty :=
  decidable_of_iff (∀ (i : Fin m) (b : Bool), c (Sum.inl i) = some b → c (Sum.inr i) ≠ some b)
    (nonempty_zeroOffsetExtremalSet_inter_subcube_iff c).symm

private def zeroFaceOfElem {m : ℕ} (y : Fin m ⊕ Fin m → ZMod 2) : Subcube (Fin m ⊕ Fin m) :=
  ⟨fun k ↦ if y k = 1 then none else some false⟩

private lemma freeSet_zeroFaceOfElem {m : ℕ} (y : Fin m ⊕ Fin m → ZMod 2) :
    (zeroFaceOfElem y).freeSet = {k | y k = 1} := by
  ext k; simp [zeroFaceOfElem, Subcube.mem_freeSet_iff]

private lemma inr_eq_one_iff_of_mem_zeroOffset {m : ℕ} {y : Fin m ⊕ Fin m → ZMod 2}
    (hy : y ∈ zeroOffsetExtremalSet m) (i : Fin m) :
    y (Sum.inr i) = 1 ↔ y (Sum.inl i) ≠ 1 := by
  rw [mem_zeroOffsetExtremalSet_iff_inr_eq.mp hy i]
  rcases zmod_two_eq_zero_or_one (y (Sum.inl i)) with hl | hl <;> simp [hl, one_add_one_zmod_two]

private lemma dim_zeroFaceOfElem {m : ℕ} {y : Fin m ⊕ Fin m → ZMod 2}
    (hy : y ∈ zeroOffsetExtremalSet m) : (zeroFaceOfElem y).dim = m := by
  rw [Subcube.dim_def, freeSet_zeroFaceOfElem]
  have himg : ({k : Fin m ⊕ Fin m | y k = 1} : Set (Fin m ⊕ Fin m)) =
      Set.range (fun i : Fin m ↦ if y (Sum.inl i) = 1 then Sum.inl i else Sum.inr i) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    rcases k with i | i
    · refine ⟨fun hi ↦ ⟨i, by simp [hi]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      by_cases hjl : y (Sum.inl j) = 1
      · simp only [hjl, ↓reduceIte, Sum.inl.injEq] at hj; exact hj ▸ hjl
      · simp [hjl] at hj
    · rw [inr_eq_one_iff_of_mem_zeroOffset hy i]
      refine ⟨fun hi ↦ ⟨i, by simp [hi]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      by_cases hjl : y (Sum.inl j) = 1
      · simp [hjl] at hj
      · simp only [hjl, ↓reduceIte, Sum.inr.injEq] at hj; exact hj ▸ hjl
  have hinj : Function.Injective
      (fun i : Fin m ↦ if y (Sum.inl i) = 1 then Sum.inl i else Sum.inr i) := by
    intro i₁ i₂ h
    dsimp only at h
    by_cases h₁ : y (Sum.inl i₁) = 1 <;> by_cases h₂ : y (Sum.inl i₂) = 1 <;>
      simp only [h₁, h₂, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    all_goals exact h
  rw [himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma eq_ite_of_mem_zeroOffsetExtremalSet_inter_of_zero_mem {m : ℕ}
    {c₀ : Subcube (Fin m ⊕ Fin m)} (hdim : c₀.dim = m)
    (h0 : (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀)
    {y : Fin m ⊕ Fin m → ZMod 2}
    (hy : y ∈ zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀) :
    y = fun k ↦ if c₀ k = none then 1 else 0 := by
  obtain ⟨hyM, hyc⟩ := hy
  have hsub : {k : Fin m ⊕ Fin m | y k = 1} ⊆ c₀.freeSet := by
    intro k hk
    rw [Subcube.mem_freeSet_iff]
    cases hck : c₀ k with
    | none => rfl
    | some b =>
      have h10 : (1 : ZMod 2) = 0 :=
        hk.symm.trans ((hyc k b hck).trans (h0 k b hck).symm)
      exact absurd h10.symm zero_ne_one
  have hcard_y : {k : Fin m ⊕ Fin m | y k = 1}.ncard = m := by
    rw [← freeSet_zeroFaceOfElem, ← Subcube.dim_def, dim_zeroFaceOfElem hyM]
  have heq_set : {k : Fin m ⊕ Fin m | y k = 1} = c₀.freeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_y, ← Subcube.dim_def, hdim])
      (Subcube.isFiniteDim_of_finite c₀)
  ext k
  have hiff : y k = 1 ↔ c₀ k = none := Set.ext_iff.mp heq_set k
  by_cases hck : c₀ k = none
  · simp [hck, hiff.mpr hck]
  · simp [hck, zmod_two_eq_zero_of_ne_one (mt hiff.mp hck)]

/-- Every `m`-dimensional face `c₀` containing `0` that intersects `zeroOffsetExtremalSet m`
meets `zeroOffsetExtremalSet m` in the unique point `fun k ↦ if c₀ k = none then 1 else 0`. -/
theorem zeroOffsetExtremalSet_inter_eq_singleton_of_zero_mem {m : ℕ}
    {c₀ : Subcube (Fin m ⊕ Fin m)} (hdim : c₀.dim = m)
    (h0 : (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀)
    (hne : (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty) :
    zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀ =
      {fun k ↦ if c₀ k = none then 1 else 0} := by
  refine Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr
    (eq_ite_of_mem_zeroOffsetExtremalSet_inter_of_zero_mem hdim h0 hy)) ?_
  obtain ⟨y, hy⟩ := hne
  rw [Set.singleton_subset_iff,
    ← eq_ite_of_mem_zeroOffsetExtremalSet_inter_of_zero_mem hdim h0 hy]
  exact hy

/-- Every `m`-dimensional face `c₀` containing `0` that intersects `zeroOffsetExtremalSet m`
intersects `zeroOffsetExtremalSet m` in `1` element. -/
theorem ncard_zeroOffsetExtremalSet_inter_of_zero_mem {m : ℕ}
    {c₀ : Subcube (Fin m ⊕ Fin m)} (hdim : c₀.dim = m)
    (h0 : (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀)
    (hne : (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty) :
    (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).ncard = 1 := by
  rw [zeroOffsetExtremalSet_inter_eq_singleton_of_zero_mem hdim h0 hne, Set.ncard_singleton]

/-- Bijection between elements of `zeroOffsetExtremalSet m` and `m`-dimensional faces of
`Fin m ⊕ Fin m` that contain `0` and intersect `zeroOffsetExtremalSet m`. -/
def zeroContainingFaceEquiv (m : ℕ) :
    zeroOffsetExtremalSet m ≃
      {c : Subcube (Fin m ⊕ Fin m) //
        c.dim = m ∧ (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c ∧
          (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty} where
  toFun y :=
    ⟨zeroFaceOfElem y.1, dim_zeroFaceOfElem y.2,
      fun k b hk ↦ by
        simp only [zeroFaceOfElem, Subcube.coe_mk] at hk
        by_cases hyk : y.1 k = 1
        · simp [hyk] at hk
        · simp only [hyk, ↓reduceIte, Option.some.injEq] at hk; subst hk; rfl,
      ⟨y.1, y.2, fun k b hk ↦ by
        simp only [zeroFaceOfElem, Subcube.coe_mk] at hk
        by_cases hyk : y.1 k = 1
        · simp [hyk] at hk
        · simp only [hyk, ↓reduceIte, Option.some.injEq] at hk
          subst hk; exact zmod_two_eq_zero_of_ne_one hyk⟩⟩
  invFun c :=
    ⟨fun k ↦ if c.1 k = none then 1 else 0, by
      have hmem : (fun k ↦ if c.1 k = none then (1 : ZMod 2) else 0) ∈
          zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c.1 := by
        rw [zeroOffsetExtremalSet_inter_eq_singleton_of_zero_mem c.2.1 c.2.2.1 c.2.2.2]
        exact Set.mem_singleton _
      exact hmem.1⟩
  left_inv y := Subtype.ext <| funext fun k ↦ by
    simp only [zeroFaceOfElem, Subcube.coe_mk]
    rcases zmod_two_eq_zero_or_one (y.1 k) with hk | hk <;> simp [hk]
  right_inv c := Subtype.ext <| Subcube.ext fun k ↦ by
    change (if (if c.1 k = none then (1 : ZMod 2) else 0) = 1 then none else some false) = c.1 k
    cases hck : c.1 k with
    | none => simp
    | some b =>
      have h0 : (0 : ZMod 2) = if b then 1 else 0 := c.2.2.1 k b hck
      cases b
      · simp
      · exact absurd h0 zero_ne_one

/-- By the uniform power-of-two intersection law, every translate `vaddSubcube x c₀` of a
`0`-containing intersecting `m`-face `c₀` meets `zeroOffsetExtremalSet m` in at most `1` point. -/
theorem ncard_zeroOffsetExtremalSet_inter_vaddSubcube_le_one {m : ℕ}
    {c₀ : Subcube (Fin m ⊕ Fin m)} (hdim : c₀.dim = m)
    (h0 : (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀)
    (hne : (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty)
    (x : Fin m ⊕ Fin m → ZMod 2) :
    (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts (vaddSubcube x c₀)).ncard ≤ 1 := by
  rw [← coe_zeroOffsetAffineSubspace m]
  exact ncard_inter_vaddSubcube_le_one_of_ncard_eq_one
    (by rw [coe_zeroOffsetAffineSubspace m]
        exact ncard_zeroOffsetExtremalSet_inter_of_zero_mem hdim h0 hne) x

/-- The number of `m`-dimensional faces containing `0` and intersecting
`zeroOffsetExtremalSet m` equals `2 ^ m`. -/
theorem card_zeroContainingFaces_inter_zeroOffsetExtremalSet (m : ℕ) :
    (Finset.univ.filter fun c₀ : Subcube (Fin m ⊕ Fin m) ↦
      c₀.dim = m ∧ (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀ ∧
        (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty).card = 2 ^ m := by
  let F₀ := Finset.univ.filter fun c₀ : Subcube (Fin m ⊕ Fin m) ↦
    c₀.dim = m ∧ (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀ ∧
      (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty
  have hcoe : (F₀ : Set (Subcube (Fin m ⊕ Fin m))) =
      {c₀ | c₀.dim = m ∧ (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀ ∧
        (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty} := by
    ext c₀
    simp [F₀]
  have hcard : Nat.card {c₀ : Subcube (Fin m ⊕ Fin m) |
      c₀.dim = m ∧ (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀ ∧
        (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty} =
      Nat.card (zeroOffsetExtremalSet m) :=
    Nat.card_congr (zeroContainingFaceEquiv m).symm
  rw [← Set.ncard_coe_finset F₀, hcoe, ← Nat.card_coe_set_eq, hcard, Nat.card_coe_set_eq,
    ncard_zeroOffsetExtremalSet]

/-- For every `m`-dimensional face `c₀` containing `0` that intersects
`zeroOffsetExtremalSet m`, there are `2 ^ m` distinct translates `vaddSubcube x c₀`
intersecting `zeroOffsetExtremalSet m`. -/
theorem card_vaddSubcube_inter_zeroOffsetExtremalSet {m : ℕ}
    {c₀ : Subcube (Fin m ⊕ Fin m)} (hdim : c₀.dim = m)
    (h0 : (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀)
    (hne : (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty) :
    ((Finset.univ.image fun x : Fin m ⊕ Fin m → ZMod 2 ↦ vaddSubcube x c₀).filter fun c ↦
      (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty).card = 2 ^ m := by
  let T := (Finset.univ.image fun x : Fin m ⊕ Fin m → ZMod 2 ↦ vaddSubcube x c₀).filter
    fun c ↦ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty
  have himg : (T : Set (Subcube (Fin m ⊕ Fin m))) =
      (fun z : Fin m ⊕ Fin m → ZMod 2 ↦ vaddSubcube z c₀) '' zeroOffsetExtremalSet m := by
    ext c
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, rfl⟩, ⟨z, hzM, hzc⟩⟩
      exact ⟨z, hzM, vaddSubcube_eq_of_zero_mem_of_mem_vaddSubcube h0 hzc⟩
    · rintro ⟨z, hzM, rfl⟩
      refine ⟨⟨z, rfl⟩, ⟨z, hzM, ?_⟩⟩
      rw [subcubeZModTwoVerts_vaddSubcube]
      exact ⟨0, h0, add_zero z⟩
  have hinj : Set.InjOn (fun z : Fin m ⊕ Fin m → ZMod 2 ↦ vaddSubcube z c₀)
      (zeroOffsetExtremalSet m) := by
    intro z₁ hz₁ z₂ hz₂ hv
    dsimp only at hv
    have hmem₁ : z₁ ∈ zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts (vaddSubcube z₁ c₀) :=
      ⟨hz₁, by rw [subcubeZModTwoVerts_vaddSubcube]; exact ⟨0, h0, add_zero z₁⟩⟩
    have hmem₂ : z₂ ∈ zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts (vaddSubcube z₁ c₀) :=
      ⟨hz₂, by rw [hv, subcubeZModTwoVerts_vaddSubcube]; exact ⟨0, h0, add_zero z₂⟩⟩
    have hle := ncard_zeroOffsetExtremalSet_inter_vaddSubcube_le_one hdim h0 hne z₁
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hle hmem₁ hmem₂
  rw [← Set.ncard_coe_finset T, himg, (Set.ncard_image_iff (Set.toFinite _)).mpr hinj,
    ncard_zeroOffsetExtremalSet]

/-- For every `m : ℕ`, at least `2 ^ (2 * m)` faces of dimension `m` in `Fin m ⊕ Fin m` intersect
`zeroOffsetExtremalSet m`, obtained by translating each of the `2 ^ m` `0`-containing intersecting
`m`-faces into `2 ^ m` distinct intersecting faces. -/
theorem two_pow_le_card_faces_inter_zeroOffsetExtremalSet (m : ℕ) :
    2 ^ (2 * m) ≤
      (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
        c.dim = m ∧ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty).card := by
  let F₀ := Finset.univ.filter fun c₀ : Subcube (Fin m ⊕ Fin m) ↦
    c₀.dim = m ∧ (0 : Fin m ⊕ Fin m → ZMod 2) ∈ subcubeZModTwoVerts c₀ ∧
      (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c₀).Nonempty
  let T : Subcube (Fin m ⊕ Fin m) → Finset (Subcube (Fin m ⊕ Fin m)) := fun c₀ ↦
    (Finset.univ.image fun x : Fin m ⊕ Fin m → ZMod 2 ↦ vaddSubcube x c₀).filter fun c ↦
      (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty
  have hsub : F₀.biUnion T ⊆ Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
      c.dim = m ∧ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty := by
    intro c hc
    obtain ⟨c₀, hc₀, hcT⟩ := Finset.mem_biUnion.mp hc
    simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hcT
    obtain ⟨⟨x, rfl⟩, hinter⟩ := hcT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dim_vaddSubcube x c₀).trans hc₀.1, hinter⟩
  have hdisj : (F₀ : Set (Subcube (Fin m ⊕ Fin m))).PairwiseDisjoint T := by
    intro c₁ hc₁ c₂ hc₂ hne
    simp only [F₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    refine Finset.disjoint_left.mpr fun c hT₁ hT₂ ↦ hne ?_
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hT₁ hT₂
    obtain ⟨⟨x₁, hx₁⟩, _⟩ := hT₁
    obtain ⟨⟨x₂, hx₂⟩, _⟩ := hT₂
    have hfree : c₁.freeSet = c₂.freeSet := by
      rw [← freeSet_vaddSubcube x₁ c₁, hx₁, ← hx₂, freeSet_vaddSubcube]
    exact eq_of_zero_mem_subcubeZModTwoVerts_of_freeSet_eq hc₁.2.1 hc₂.2.1 hfree
  have hcard : (F₀.biUnion T).card = 2 ^ (2 * m) := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∀ c₀ ∈ F₀, (T c₀).card = 2 ^ m := fun c₀ hc₀ ↦ by
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀
      exact card_vaddSubcube_inter_zeroOffsetExtremalSet hc₀.1 hc₀.2.1 hc₀.2.2
    rw [Finset.sum_congr rfl hsum, Finset.sum_const,
      card_zeroContainingFaces_inter_zeroOffsetExtremalSet, smul_eq_mul, ← pow_add, two_mul]
  exact hcard ▸ Finset.card_le_card hsub

private def validPairFinset (p₁ p₂ : Bool) : Finset (Option Bool × Option Bool) :=
  Finset.univ.filter fun q : Option Bool × Option Bool ↦
    decide (q.1 = none) = p₁ ∧ decide (q.2 = none) = p₂ ∧
      ∀ b : Bool, q.1 = some b → q.2 ≠ some b

private lemma card_validPairFinset (p₁ p₂ : Bool) :
    (validPairFinset p₁ p₂).card = if (p₁ && p₂) then 1 else 2 := by
  cases p₁ <;> cases p₂ <;> decide

private def subcubeSumPairEquiv (m : ℕ) :
    Subcube (Fin m ⊕ Fin m) ≃ (Fin m → Option Bool × Option Bool) where
  toFun c i := (c (Sum.inl i), c (Sum.inr i))
  invFun f := ⟨Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)⟩
  left_inv c := Subcube.ext fun k ↦ by cases k <;> rfl
  right_inv _ := funext fun _ ↦ rfl

/-- Exact fiber count for a fixed free-coordinate set `σ`: if `σ` contains `r` matched pairs
`{Sum.inl i, Sum.inr i}`, then `2 ^ (m - r)` faces with `freeFinset = σ` intersect
`zeroOffsetExtremalSet m`. -/
theorem card_faces_freeFinset_inter_zeroOffsetExtremalSet (m : ℕ)
    (σ : Finset (Fin m ⊕ Fin m)) :
    (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
      (Subcube.isFiniteDim_of_finite c).freeFinset = σ ∧
        (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty).card =
      2 ^ (m - (Finset.univ.filter fun i : Fin m ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ).card) := by
  let F := Fintype.piFinset fun i : Fin m ↦
    validPairFinset (decide (Sum.inl i ∈ σ)) (decide (Sum.inr i ∈ σ))
  have hmap :
      (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
        (Subcube.isFiniteDim_of_finite c).freeFinset = σ ∧
           (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty) =
        F.map (subcubeSumPairEquiv m).symm.toEmbedding := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, F, Fintype.mem_piFinset, validPairFinset,
      nonempty_zeroOffsetExtremalSet_inter_subcube_iff, Finset.ext_iff,
      Subcube.mem_freeFinset_iff, Sum.forall, subcubeSumPairEquiv, Equiv.coe_fn_mk,
      decide_eq_decide]
    exact ⟨fun ⟨hfree, hinter⟩ i ↦ ⟨hfree.1 i, hfree.2 i, hinter i⟩,
      fun h ↦ ⟨⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1⟩, fun i ↦ (h i).2.2⟩⟩
  rw [hmap, Finset.card_map, Fintype.card_piFinset]
  simp_rw [card_validPairFinset, Bool.and_eq_true, decide_eq_true_eq]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hsdiff : (Finset.univ.filter fun i : Fin m ↦ ¬ (Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ)) =
      (Finset.univ : Finset (Fin m)) \
        Finset.univ.filter (fun i : Fin m ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ) := by ext i; simp
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Exact sum formula over `m`-element free-coordinate sets `σ` for the number of `m`-dimensional
faces intersecting `zeroOffsetExtremalSet m`. -/
theorem card_faces_inter_zeroOffsetExtremalSet_eq_sum (m : ℕ) :
    (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
      c.dim = m ∧ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty).card =
      ∑ σ ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)).powersetCard m,
        2 ^ (m - (Finset.univ.filter fun i : Fin m ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ).card) := by
  have hpart :
      (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
        c.dim = m ∧ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty) =
        ((Finset.univ : Finset (Fin m ⊕ Fin m)).powersetCard m).biUnion fun σ ↦
          Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
            (Subcube.isFiniteDim_of_finite c).freeFinset = σ ∧
              (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨hdim, hinter⟩ ↦ ⟨(Subcube.isFiniteDim_of_finite c).freeFinset,
        (Subcube.isFiniteDim_of_finite c).card_freeFinset.trans hdim, rfl, hinter⟩,
      fun ⟨σ, hcard, hfree, hinter⟩ ↦
        ⟨(Subcube.isFiniteDim_of_finite c).card_freeFinset.symm.trans (hfree ▸ hcard), hinter⟩⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun σ _ ↦ card_faces_freeFinset_inter_zeroOffsetExtremalSet m σ
  · intro σ₁ _ σ₂ _ hne
    refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.1.symm.trans hc₂.1)

private def transversalFreeFinset {m : ℕ} (g : Fin m → Bool) : Finset (Fin m ⊕ Fin m) :=
  Finset.univ.image fun i : Fin m ↦ if g i then Sum.inl i else Sum.inr i

private lemma mem_inl_transversalFreeFinset {m : ℕ} (g : Fin m → Bool) (i : Fin m) :
    Sum.inl i ∈ transversalFreeFinset g ↔ g i = true := by
  simp only [transversalFreeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hgi ↦ ⟨i, by simp [hgi]⟩⟩
  cases hgj : g j <;>
    simp only [hgj, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, reduceCtorEq] at hj
  exact hj ▸ hgj

private lemma mem_inr_transversalFreeFinset {m : ℕ} (g : Fin m → Bool) (i : Fin m) :
    Sum.inr i ∈ transversalFreeFinset g ↔ g i = false := by
  simp only [transversalFreeFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hgi ↦ ⟨i, by simp [hgi]⟩⟩
  cases hgj : g j <;>
    simp only [hgj, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, reduceCtorEq] at hj
  exact hj ▸ hgj

private lemma card_transversalFreeFinset {m : ℕ} (g : Fin m → Bool) :
    (transversalFreeFinset g).card = m := by
  rw [transversalFreeFinset, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    dsimp only at h
    cases h₁ : g i₁ <;> cases h₂ : g i₂ <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h
    all_goals exact h

private lemma transversalFreeFinset_injective (m : ℕ) :
    Function.Injective (transversalFreeFinset (m := m)) := fun g₁ g₂ h ↦
  funext fun i ↦ Bool.eq_iff_iff.mpr <| by
    rw [← mem_inl_transversalFreeFinset g₁ i, h, mem_inl_transversalFreeFinset g₂ i]

private lemma sum_transversalFreeFinset_eq (m : ℕ) :
    ∑ σ ∈ Finset.univ.image (transversalFreeFinset (m := m)),
        2 ^ (m - (Finset.univ.filter fun i : Fin m ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ).card) =
      2 ^ (2 * m) := by
  have hterm : ∀ σ ∈ Finset.univ.image (transversalFreeFinset (m := m)),
      2 ^ (m - (Finset.univ.filter fun i : Fin m ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ).card) =
        2 ^ m := by
    intro σ hσ
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hσ
    have hemp : (Finset.univ.filter fun i : Fin m ↦
        Sum.inl i ∈ transversalFreeFinset g ∧ Sum.inr i ∈ transversalFreeFinset g) = ∅ := by
      ext i; simp [mem_inl_transversalFreeFinset, mem_inr_transversalFreeFinset]
    rw [hemp, Finset.card_empty, Nat.sub_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_image_of_injective _ (transversalFreeFinset_injective m),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, smul_eq_mul,
    ← pow_add, two_mul]

private lemma image_transversalFreeFinset_subset (m : ℕ) :
    Finset.univ.image (transversalFreeFinset (m := m)) ⊆
      (Finset.univ : Finset (Fin m ⊕ Fin m)).powersetCard m := by
  intro σ hσ
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hσ
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_transversalFreeFinset g⟩

/-- For every `m ≥ 2` (even block length `n = 2m ≥ 4`), strictly more than `2 ^ (2 * m)` faces of
dimension `m` in `Fin m ⊕ Fin m` intersect `zeroOffsetExtremalSet m`. -/
theorem two_pow_lt_card_faces_inter_zeroOffsetExtremalSet {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (2 * m) <
      (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
        c.dim = m ∧ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty).card := by
  rw [card_faces_inter_zeroOffsetExtremalSet_eq_sum, ← sum_transversalFreeFinset_eq m]
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  let σ₀ : Finset (Fin m ⊕ Fin m) :=
    insert (Sum.inr i₀) ((Finset.univ.erase i₁).image Sum.inl)
  have hnin : Sum.inr i₀ ∉ (Finset.univ.erase i₁).image Sum.inl := by simp
  have hσ₀_mem : σ₀ ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)).powersetCard m := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hnin, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    omega
  have hσ₀_notMem : σ₀ ∉ Finset.univ.image (transversalFreeFinset (m := m)) := by
    intro hmem
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hmem
    have hl : Sum.inl i₀ ∈ σ₀ := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i₀, Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i₀⟩, rfl⟩)
    have hr : Sum.inr i₀ ∈ σ₀ := Finset.mem_insert_self _ _
    rw [← hg, mem_inl_transversalFreeFinset] at hl
    rw [← hg, mem_inr_transversalFreeFinset] at hr
    cases hl.symm.trans hr
  exact Finset.sum_lt_sum_of_subset (image_transversalFreeFinset_subset m) hσ₀_mem hσ₀_notMem
    (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) (fun _ _ _ ↦ Nat.zero_le _)

/-- At `m = 0` (`n = 0`), the number of `0`-dimensional faces intersecting
`zeroOffsetExtremalSet 0` equals `1 = 2 ^ (2 * 0)`. -/
theorem card_faces_inter_zeroOffsetExtremalSet_zero :
    (Finset.univ.filter fun c : Subcube (Fin 0 ⊕ Fin 0) ↦
      c.dim = 0 ∧ (zeroOffsetExtremalSet 0 ∩ subcubeZModTwoVerts c).Nonempty).card = 1 := by
  rw [card_faces_inter_zeroOffsetExtremalSet_eq_sum, Finset.powersetCard_zero,
    Finset.sum_singleton]
  rfl

/-- At `m = 1` (`n = 2`), the number of `1`-dimensional faces intersecting
`zeroOffsetExtremalSet 1` equals `4 = 2 ^ (2 * 1)`. -/
theorem card_faces_inter_zeroOffsetExtremalSet_one :
    (Finset.univ.filter fun c : Subcube (Fin 1 ⊕ Fin 1) ↦
      c.dim = 1 ∧ (zeroOffsetExtremalSet 1 ∩ subcubeZModTwoVerts c).Nonempty).card = 4 := by
  rw [card_faces_inter_zeroOffsetExtremalSet_eq_sum]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Fin 1 ⊕ Fin 1)).powersetCard 1,
      2 ^ (1 - (Finset.univ.filter fun i : Fin 1 ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ).card) = 2 := by
    intro σ hσ
    have hcard : σ.card = 1 := (Finset.mem_powersetCard.mp hσ).2
    have hemp : (Finset.univ.filter fun i : Fin 1 ↦ Sum.inl i ∈ σ ∧ Sum.inr i ∈ σ) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hl hr
      have hsub : ({Sum.inl i, Sum.inr i} : Finset (Fin 1 ⊕ Fin 1)) ⊆ σ := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have h2 : 2 ≤ σ.card := by
        have hpair : ({Sum.inl i, Sum.inr i} : Finset (Fin 1 ⊕ Fin 1)).card = 2 := by simp
        exact hpair ▸ Finset.card_le_card hsub
      omega
    rw [hemp, Finset.card_empty]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ]
  decide

/-- Exact boundary characterization: the number of `m`-dimensional faces intersecting
`zeroOffsetExtremalSet m` equals `2 ^ (2 * m)` if and only if `m < 2` (`n = 2m ∈ {0, 2}`). -/
theorem card_faces_inter_zeroOffsetExtremalSet_eq_two_pow_iff (m : ℕ) :
    (Finset.univ.filter fun c : Subcube (Fin m ⊕ Fin m) ↦
      c.dim = m ∧ (zeroOffsetExtremalSet m ∩ subcubeZModTwoVerts c).Nonempty).card =
        2 ^ (2 * m) ↔ m < 2 := by
  refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    have hlt := two_pow_lt_card_faces_inter_zeroOffsetExtremalSet (Nat.le_of_not_lt hge)
    omega
  · rcases m with _ | _ | _
    · exact card_faces_inter_zeroOffsetExtremalSet_zero
    · exact card_faces_inter_zeroOffsetExtremalSet_one
    · omega

end ZeroOffsetExtremal

end Papers.arxiv_2107_14576
