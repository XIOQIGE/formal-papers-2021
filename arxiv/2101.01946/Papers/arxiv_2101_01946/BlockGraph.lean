module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "Tight quasi-symmetric
   designs", arXiv:2101.01946v1, https://arxiv.org/abs/2101.01946v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2101_01946.Defs

import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Graph Strong Regularity, Spectral Decomposition, and Cameron's Proof of Part (a)

This module formalizes the block-graph and matrix-rank analysis of Peter J. Cameron's
*Tight quasi-symmetric designs* (`arXiv:2101.01946v1`, `main.tex:67-115`):

- Point-block incidence identities for `N = pointBlockIncidence B`:
  `N * Nᵀ = (r - l) I + l J` and `Nᵀ * N = (k - x) I + (y - x) A + x J`.
- **Goethals–Seidel (1970)** (`main.tex:71-72`): the block graph `Γ = blockGraph B y` of a
  quasi-symmetric design is regular and strongly regular (`Γ.IsStronglyRegular`), with
  eigenspaces `V₀ = span {1}` (dimension `1`), `V₁ = span {g_x} ∩ 1⊥` (eigenvalue
  `(r - l - k + x) / (y - x)`), and `V₂ = (span {g_x})⊥` (eigenvalue `-(k - x) / (y - x)`).
- Cameron's key pair-block matrix identity (`main.tex:103`):
  `Mᵀ * M = k.choose 2 • I + y.choose 2 • A + x.choose 2 • (J - I - A)`,
  together with the eliminated form
  `2 • (Mᵀ * M) = (k - x)(k - y) • I + (y + x - 1) • (Nᵀ * N) - (x * y) • J`.
- **Proof of Part (a)** (`main.tex:83-84, 96-114`): `Mᵀ * M` has strictly positive eigenvalues
  on `V₀`, `V₁`, and `V₂`, hence `M` is injective and `#B ≤ v.choose 2`.
-/

public section

namespace Papers.arxiv_2101_01946

open Finset Matrix

section MatrixDefsAndSubspaces

variable {V : Type*}

/-- The all-ones matrix `J` on index type `ι` over `ℝ`. -/
def allOnesMatrix (ι : Type*) : Matrix ι ι ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Entry formula for `allOnesMatrix`. -/
@[simp]
lemma allOnesMatrix_apply {ι : Type*} (i j : ι) : allOnesMatrix ι i j = 1 := by
  rfl

/-- The all-ones vector on index type `ι` over `ℝ`. -/
def allOnesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1

/-- Entry formula for `allOnesVec`. -/
@[simp]
lemma allOnesVec_apply {ι : Type*} (i : ι) : allOnesVec ι i = 1 := by
  rfl

/-- Multiplication of a vector by the all-ones matrix `J`: `J *ᵥ u = (1 ⬝ᵥ u) • 1`. -/
lemma allOnesMatrix_mulVec {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    allOnesMatrix ι *ᵥ u = (dotProduct (allOnesVec ι) u) • allOnesVec ι := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- The `1`-dimensional subspace `V₀ = span {1}` of `B → ℝ`. -/
def blockV0 (B : Finset (Finset V)) : Submodule ℝ (B → ℝ) :=
  Submodule.span ℝ {allOnesVec B}

/-- Membership characterization for `blockV0`. -/
@[simp]
lemma mem_blockV0 {B : Finset (Finset V)} {v : B → ℝ} :
    v ∈ blockV0 B ↔ ∃ c : ℝ, c • allOnesVec B = v := by
  rw [blockV0, Submodule.mem_span_singleton]

/-- The subspace `V₀₁ = span {g_x : x ∈ V}` of `B → ℝ` spanned by point indicators on blocks. -/
def blockV01 [DecidableEq V] (B : Finset (Finset V)) : Submodule ℝ (B → ℝ) :=
  Submodule.span ℝ (Set.range (blockPointIndicator B))

/-- The subspace `V₁ = V₀₁ ∩ V₀⊥` of `B → ℝ`. -/
def blockV1 [DecidableEq V] (B : Finset (Finset V)) : Submodule ℝ (B → ℝ) where
  carrier := {v | v ∈ blockV01 B ∧ dotProduct (allOnesVec B) v = 0}
  add_mem' {u w} hu hw := ⟨Submodule.add_mem _ hu.1 hw.1, by simp [dotProduct_add, hu.2, hw.2]⟩
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  smul_mem' c {u} hu := ⟨Submodule.smul_mem _ c hu.1, by simp [dotProduct_smul, hu.2]⟩

/-- Membership characterization for `blockV1`. -/
@[simp]
lemma mem_blockV1 [DecidableEq V] {B : Finset (Finset V)} {v : B → ℝ} :
    v ∈ blockV1 B ↔ v ∈ blockV01 B ∧ dotProduct (allOnesVec B) v = 0 := by
  rfl

/-- The subspace `V₂ = V₀₁⊥ = ker(N)` of `B → ℝ` orthogonal to every point indicator `g_x`. -/
def blockV2 [DecidableEq V] (B : Finset (Finset V)) : Submodule ℝ (B → ℝ) where
  carrier := {v | ∀ x : V, dotProduct (blockPointIndicator B x) v = 0}
  add_mem' {u w} hu hw x := by simp [dotProduct_add, hu x, hw x]
  zero_mem' x := by simp
  smul_mem' c {u} hu x := by simp [dotProduct_smul, hu x]

/-- Membership characterization for `blockV2`. -/
@[simp]
lemma mem_blockV2 [DecidableEq V] {B : Finset (Finset V)} {v : B → ℝ} :
    v ∈ blockV2 B ↔ ∀ x : V, dotProduct (blockPointIndicator B x) v = 0 := by
  rfl

private lemma card_subtype_filter_eq {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun x : s ↦ P x.1) = #(s.filter P) := by
  refine Finset.card_bij (fun (x : s) _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨x.2, hx⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    simp only [mem_filter] at hy
    exact ⟨⟨y, hy.1⟩, by simp [hy.2], rfl⟩

/-- Entrywise formula for `N * Nᵀ`: the `(p, q)` entry counts blocks containing both `p` and `q`. -/
lemma pointBlockIncidence_mul_transpose_apply [DecidableEq V] (B : Finset (Finset V)) (p q : V) :
    (pointBlockIncidence B * (pointBlockIncidence B)ᵀ) p q =
      (#(B.filter fun b ↦ p ∈ b ∧ q ∈ b) : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pointBlockIncidence_apply]
  trans ∑ b : B, if p ∈ b.1 ∧ q ∈ b.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hp : p ∈ b.1 <;> by_cases hq : q ∈ b.1 <;> simp [hp, hq]
  · rw [Finset.sum_boole]
    congr 1
    exact card_subtype_filter_eq B (fun b ↦ p ∈ b ∧ q ∈ b)

/-- `N *ᵥ 1 = r • 1` when every point lies in `r` blocks. -/
lemma pointBlockIncidence_mulVec_ones [DecidableEq V] {B : Finset (Finset V)} {r : ℕ}
    (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) :
    pointBlockIncidence B *ᵥ allOnesVec B = (r : ℝ) • allOnesVec V := by
  ext p
  simp only [Matrix.mulVec, dotProduct, pointBlockIncidence_apply, allOnesVec_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_boole]
  congr 1
  rw [card_subtype_filter_eq B (fun b ↦ p ∈ b), hr p]

/-- `v ∈ blockV2 B` iff `N *ᵥ v = 0`. -/
lemma mem_blockV2_iff_mulVec_eq_zero [DecidableEq V] (B : Finset (Finset V)) (v : B → ℝ) :
    v ∈ blockV2 B ↔ pointBlockIncidence B *ᵥ v = 0 := by
  rw [mem_blockV2, funext_iff]
  simp only [Matrix.mulVec, dotProduct, pointBlockIncidence_apply, blockPointIndicator_apply,
    Pi.zero_apply]

end MatrixDefsAndSubspaces

section IncidenceIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `(v, k, l)`-BIBD with replication number `r`, `N * Nᵀ = (r - l) I + l J`. -/
theorem pointBlockIncidence_mul_transpose {B : Finset (Finset V)} {v k l r : ℕ}
    (hB : B.IsBIBD v k l) (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) :
    pointBlockIncidence B * (pointBlockIncidence B)ᵀ =
      ((r : ℝ) - (l : ℝ)) • (1 : Matrix V V ℝ) + (l : ℝ) • allOnesMatrix V := by
  ext p q
  rw [pointBlockIncidence_mul_transpose_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply,
    smul_eq_mul, mul_one]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true, and_self, hr p]
    ring
  · simp only [hpq, ite_false, mul_zero, zero_add]
    rw [hB.card_filter_pair_eq hpq]

/-- Entrywise formula for `Nᵀ * N`: the `(b₁, b₂)` entry is `#(b₁ ∩ b₂)`. -/
lemma pointBlockIncidence_transpose_mul_apply (B : Finset (Finset V)) (b₁ b₂ : B) :
    ((pointBlockIncidence B)ᵀ * pointBlockIncidence B) b₁ b₂ = (#(b₁.1 ∩ b₂.1) : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pointBlockIncidence_apply]
  trans ∑ p : V, if p ∈ b₁.1 ∩ b₂.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p ∈ b₁.1 <;> by_cases h2 : p ∈ b₂.1 <;> simp [h1, h2]
  · rw [Finset.sum_boole]
    congr 1
    congr 1
    ext p
    simp

/-- For a quasi-symmetric design with intersection sizes `{x, y}` (`x < y`),
`Nᵀ * N = (k - x) I + (y - x) A + x J`. -/
theorem pointBlockIncidence_transpose_mul {B : Finset (Finset V)} {v k l x y : ℕ}
    (hB : B.IsBIBD v k l) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y) :
    (pointBlockIncidence B)ᵀ * pointBlockIncidence B =
      ((k : ℝ) - (x : ℝ)) • (1 : Matrix B B ℝ) +
        ((y : ℝ) - (x : ℝ)) • (blockGraph B y).adjMatrix ℝ +
        (x : ℝ) • allOnesMatrix B := by
  ext b₁ b₂
  rw [pointBlockIncidence_transpose_mul_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    blockGraph_adj, allOnesMatrix_apply, smul_eq_mul, mul_one]
  by_cases h : b₁ = b₂
  · subst h
    simp only [ite_true, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero, add_zero,
      inter_self, hB.card_block b₁.2]
    ring
  · simp only [h, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
    rcases hinter b₁ b₂ h with hx | hy
    · simp [hx, hxy.ne]
    · simp only [hy, ite_true, mul_one]
      ring

/-- `Nᵀ *ᵥ 1 = k • 1` when every block has cardinality `k`. -/
lemma pointBlockIncidence_transpose_mulVec_ones {B : Finset (Finset V)} {k : ℕ}
    (hk : ∀ β ∈ B, #β = k) :
    (pointBlockIncidence B)ᵀ *ᵥ allOnesVec V = (k : ℝ) • allOnesVec B := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pointBlockIncidence_apply,
    allOnesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun p : V ↦ p ∈ b.1) = b.1 := by ext p; simp
  rw [hfilt, hk b.1 b.2]

/-- `(Nᵀ *ᵥ u)` equals `∑ x, u x • blockPointIndicator B x`. -/
lemma pointBlockIncidence_transpose_mulVec_eq_sum (B : Finset (Finset V)) (u : V → ℝ) :
    (pointBlockIncidence B)ᵀ *ᵥ u = ∑ x : V, u x • blockPointIndicator B x := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pointBlockIncidence_apply,
    Finset.sum_apply, Pi.smul_apply, blockPointIndicator_apply, smul_eq_mul, mul_comm]

/-- `blockV01 B` is the range of `(pointBlockIncidence B)ᵀ.mulVec`. -/
lemma mem_blockV01_iff_exists_mulVec (B : Finset (Finset V)) (v : B → ℝ) :
    v ∈ blockV01 B ↔ ∃ u : V → ℝ, (pointBlockIncidence B)ᵀ *ᵥ u = v := by
  constructor
  · intro hv
    rw [blockV01, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, pointBlockIncidence_transpose_mulVec_eq_sum B u⟩
  · rintro ⟨u, rfl⟩
    rw [pointBlockIncidence_transpose_mulVec_eq_sum]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end IncidenceIdentities

section BlockSubspaceOrthogonality

variable {V : Type*} [Finite V] [DecidableEq V]

/-- For a uniform block family with `k > 0`, `blockV0 B ≤ blockV01 B`. -/
lemma blockV0_le_blockV01 {B : Finset (Finset V)} {k : ℕ}
    (hk : ∀ β ∈ B, #β = k) (hkpos : 0 < k) :
    blockV0 B ≤ blockV01 B := by
  have := Fintype.ofFinite V
  rw [blockV0, Submodule.span_singleton_le_iff_mem, mem_blockV01_iff_exists_mulVec]
  refine ⟨((k : ℝ)⁻¹) • allOnesVec V, ?_⟩
  rw [Matrix.mulVec_smul, pointBlockIncidence_transpose_mulVec_ones hk, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

/-- For any `v ∈ blockV2 B`, `1 ⬝ᵥ v = 0` when `k > 0`. -/
lemma dotProduct_allOnes_eq_zero_of_mem_blockV2 {B : Finset (Finset V)} {k : ℕ}
    (hk : ∀ β ∈ B, #β = k) (hkpos : 0 < k) {v : B → ℝ} (hv : v ∈ blockV2 B) :
    dotProduct (allOnesVec B) v = 0 := by
  have := Fintype.ofFinite V
  have h1 : (k : ℝ) * dotProduct (allOnesVec B) v = 0 := by
    calc
      (k : ℝ) * dotProduct (allOnesVec B) v
          = dotProduct ((k : ℝ) • allOnesVec B) v := by rw [smul_dotProduct, smul_eq_mul]
      _ = dotProduct ((pointBlockIncidence B)ᵀ *ᵥ allOnesVec V) v := by
            rw [pointBlockIncidence_transpose_mulVec_ones hk]
      _ = dotProduct (allOnesVec V) (pointBlockIncidence B *ᵥ v) :=
            dotProduct_transpose_mulVec _ _ _
      _ = 0 := by rw [(mem_blockV2_iff_mulVec_eq_zero B v).mp hv, dotProduct_zero]
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Every vector in `blockV01 B` is orthogonal to every vector in `blockV2 B`. -/
lemma dotProduct_eq_zero_of_mem_blockV01_of_mem_blockV2 {B : Finset (Finset V)}
    {v₁ v₂ : B → ℝ} (hv₁ : v₁ ∈ blockV01 B) (hv₂ : v₂ ∈ blockV2 B) :
    dotProduct v₁ v₂ = 0 := by
  have := Fintype.ofFinite V
  obtain ⟨u, rfl⟩ := (mem_blockV01_iff_exists_mulVec B v₁).mp hv₁
  rw [dotProduct_transpose_mulVec, (mem_blockV2_iff_mulVec_eq_zero B v₂).mp hv₂, dotProduct_zero]

end BlockSubspaceOrthogonality

section IncidenceSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vector in `blockV1 B` is an eigenvector of `Nᵀ * N` with eigenvalue `r - l`. -/
lemma pointBlockIncidence_transpose_mul_on_blockV1 {B : Finset (Finset V)} {v k l r : ℕ}
    (hB : B.IsBIBD v k l) (hrpos : 0 < r)
    (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) {w : B → ℝ} (hw : w ∈ blockV1 B) :
    ((pointBlockIncidence B)ᵀ * pointBlockIncidence B) *ᵥ w = ((r : ℝ) - (l : ℝ)) • w := by
  obtain ⟨u, rfl⟩ := (mem_blockV01_iff_exists_mulVec B w).mp hw.1
  have horth : dotProduct (allOnesVec B) ((pointBlockIncidence B)ᵀ *ᵥ u) = 0 := hw.2
  have hsum : dotProduct (allOnesVec V) u = 0 := by
    have h1 : (r : ℝ) * dotProduct (allOnesVec V) u = 0 := by
      calc
        (r : ℝ) * dotProduct (allOnesVec V) u
            = dotProduct ((r : ℝ) • allOnesVec V) u := by rw [smul_dotProduct, smul_eq_mul]
        _ = dotProduct (pointBlockIncidence B *ᵥ allOnesVec B) u := by
              rw [pointBlockIncidence_mulVec_ones hr]
        _ = dotProduct u (pointBlockIncidence B *ᵥ allOnesVec B) := dotProduct_comm _ _
        _ = dotProduct ((pointBlockIncidence B)ᵀ *ᵥ u) (allOnesVec B) :=
              (dotProduct_transpose_mulVec _ _ _).symm
        _ = dotProduct (allOnesVec B) ((pointBlockIncidence B)ᵀ *ᵥ u) := dotProduct_comm _ _
        _ = 0 := horth
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hNNt : (pointBlockIncidence B * (pointBlockIncidence B)ᵀ) *ᵥ u =
      ((r : ℝ) - (l : ℝ)) • u := by
    rw [pointBlockIncidence_mul_transpose hB hr, add_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, allOnesMatrix_mulVec, hsum, zero_smul, smul_zero, add_zero]
  have hassoc : pointBlockIncidence B *ᵥ (pointBlockIncidence B)ᵀ *ᵥ u =
      (pointBlockIncidence B * (pointBlockIncidence B)ᵀ) *ᵥ u :=
    Matrix.mulVec_mulVec u (pointBlockIncidence B) (pointBlockIncidence B)ᵀ
  rw [← Matrix.mulVec_mulVec, hassoc, hNNt, Matrix.mulVec_smul]

/-- Every vector in `blockV2 B` lies in `ker(Nᵀ * N)`. -/
lemma pointBlockIncidence_transpose_mul_on_blockV2 (B : Finset (Finset V)) {w : B → ℝ}
    (hw : w ∈ blockV2 B) :
    ((pointBlockIncidence B)ᵀ * pointBlockIncidence B) *ᵥ w = 0 := by
  rw [← Matrix.mulVec_mulVec, (mem_blockV2_iff_mulVec_eq_zero B w).mp hw, Matrix.mulVec_zero]

/-- Explicit orthogonal decomposition `ℝ^B = blockV0 B + blockV1 B + blockV2 B` for any
`(v, k, l)`-BIBD with `2 ≤ k < v`. -/
theorem blockSpace_decomp {B : Finset (Finset V)} {v k l r : ℕ}
    (hB : B.IsBIBD v k l) (hlr : l < r) (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r)
    (hBne : B.Nonempty) (w : B → ℝ) :
    ∃ w₀ ∈ blockV0 B, ∃ w₁ ∈ blockV1 B, ∃ w₂ ∈ blockV2 B, w = w₀ + w₁ + w₂ := by
  have hbpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hBne)
  have hrl_ne : (r : ℝ) - (l : ℝ) ≠ 0 := by
    have : (l : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hlr
    linarith
  let c : ℝ := dotProduct (allOnesVec B) w / (#B : ℝ)
  let w₀ : B → ℝ := c • allOnesVec B
  let w' : B → ℝ := w - w₀
  have hw₀ : w₀ ∈ blockV0 B := Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have horth' : dotProduct (allOnesVec B) w' = 0 := by
    have hdot1 : dotProduct (allOnesVec B) (allOnesVec B) = (#B : ℝ) := by
      simp [dotProduct]
    simp only [w', w₀, dotProduct_sub, dotProduct_smul, hdot1, smul_eq_mul, c]
    field_simp [hbpos.ne']
    ring
  have hNw'_sum : dotProduct (allOnesVec V) (pointBlockIncidence B *ᵥ w') = 0 := by
    calc
      dotProduct (allOnesVec V) (pointBlockIncidence B *ᵥ w')
          = dotProduct ((pointBlockIncidence B)ᵀ *ᵥ allOnesVec V) w' :=
              (dotProduct_transpose_mulVec _ _ _).symm
      _ = (k : ℝ) * dotProduct (allOnesVec B) w' := by
            rw [pointBlockIncidence_transpose_mulVec_ones (fun _ h ↦ hB.card_block h),
              smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [horth', mul_zero]
  let w₁ : B → ℝ := ((r : ℝ) - (l : ℝ))⁻¹ • ((pointBlockIncidence B)ᵀ *ᵥ
    (pointBlockIncidence B *ᵥ w'))
  let w₂ : B → ℝ := w' - w₁
  have hw₁ : w₁ ∈ blockV1 B := by
    refine ⟨?_, ?_⟩
    · rw [mem_blockV01_iff_exists_mulVec]
      exact ⟨((r : ℝ) - (l : ℝ))⁻¹ • (pointBlockIncidence B *ᵥ w'),
        by simp [w₁, Matrix.mulVec_smul]⟩
    · simp only [w₁, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (allOnesVec B)
          ((pointBlockIncidence B)ᵀ *ᵥ (pointBlockIncidence B *ᵥ w')) = 0 := by
        calc
          dotProduct (allOnesVec B)
              ((pointBlockIncidence B)ᵀ *ᵥ (pointBlockIncidence B *ᵥ w'))
              = dotProduct ((pointBlockIncidence B)ᵀ *ᵥ (pointBlockIncidence B *ᵥ w'))
                  (allOnesVec B) := dotProduct_comm _ _
          _ = dotProduct (pointBlockIncidence B *ᵥ w')
                (pointBlockIncidence B *ᵥ allOnesVec B) := dotProduct_transpose_mulVec _ _ _
          _ = dotProduct (pointBlockIncidence B *ᵥ allOnesVec B)
                (pointBlockIncidence B *ᵥ w') := dotProduct_comm _ _
          _ = (r : ℝ) * dotProduct (allOnesVec V) (pointBlockIncidence B *ᵥ w') := by
                rw [pointBlockIncidence_mulVec_ones hr, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [hNw'_sum, mul_zero]
      rw [hdot, mul_zero]
  have hw₂ : w₂ ∈ blockV2 B := by
    rw [mem_blockV2_iff_mulVec_eq_zero]
    have hNw₁ : pointBlockIncidence B *ᵥ w₁ = pointBlockIncidence B *ᵥ w' := by
      simp only [w₁, Matrix.mulVec_smul]
      have hassoc : pointBlockIncidence B *ᵥ (pointBlockIncidence B)ᵀ *ᵥ
          (pointBlockIncidence B *ᵥ w') =
          (pointBlockIncidence B * (pointBlockIncidence B)ᵀ) *ᵥ
            (pointBlockIncidence B *ᵥ w') :=
        Matrix.mulVec_mulVec (pointBlockIncidence B *ᵥ w')
          (pointBlockIncidence B) (pointBlockIncidence B)ᵀ
      rw [hassoc, pointBlockIncidence_mul_transpose hB hr, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, allOnesMatrix_mulVec, hNw'_sum, zero_smul, smul_zero, add_zero, smul_smul,
        inv_mul_cancel₀ hrl_ne, one_smul]
    simp only [w₂, Matrix.mulVec_sub, hNw₁, sub_self]
  refine ⟨w₀, hw₀, w₁, hw₁, w₂, hw₂, ?_⟩
  simp only [w₂, w']
  abel

end IncidenceSpectral

section GoethalsSeidel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Regularity equation for the block graph `Γ = blockGraph B y`:
`(A *ᵥ 1) b = (r * k - (k - x) - x * #B) / (y - x)` for every block `b : B`. -/
lemma blockGraph_adjMatrix_mulVec_ones {B : Finset (Finset V)} {v k l r x y : ℕ}
    (hB : B.IsBIBD v k l) (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y) :
    ((y : ℝ) - (x : ℝ)) • ((blockGraph B y).adjMatrix ℝ *ᵥ allOnesVec B) =
      ((r : ℝ) * (k : ℝ) - ((k : ℝ) - (x : ℝ)) - (x : ℝ) * (#B : ℝ)) • allOnesVec B := by
  have h1 : ((pointBlockIncidence B)ᵀ * pointBlockIncidence B) *ᵥ allOnesVec B =
      ((r : ℝ) * (k : ℝ)) • allOnesVec B := by
    rw [← Matrix.mulVec_mulVec, pointBlockIncidence_mulVec_ones hr, Matrix.mulVec_smul,
      pointBlockIncidence_transpose_mulVec_ones (fun _ h ↦ hB.card_block h), smul_smul]
  rw [pointBlockIncidence_transpose_mul hB hxy hinter, add_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, allOnesMatrix_mulVec] at h1
  have hdot : dotProduct (allOnesVec B) (allOnesVec B) = (#B : ℝ) := by simp [dotProduct]
  rw [hdot, smul_smul] at h1
  ext b
  have hb := congr_fun h1 b
  simp only [Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one] at hb ⊢
  linarith

/-- The block graph `Γ = blockGraph B y` of a quasi-symmetric design is regular. -/
theorem blockGraph_isRegularOfDegree {B : Finset (Finset V)} {v k l r x y : ℕ}
    (hB : B.IsBIBD v k l) (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y)
    (hBne : B.Nonempty) :
    ∃ d : ℕ, (blockGraph B y).IsRegularOfDegree d ∧
      ((y : ℝ) - (x : ℝ)) * (d : ℝ) =
        (r : ℝ) * (k : ℝ) - ((k : ℝ) - (x : ℝ)) - (x : ℝ) * (#B : ℝ) := by
  obtain ⟨b₀, hb₀⟩ := hBne
  let d : ℕ := (blockGraph B y).degree ⟨b₀, hb₀⟩
  have hne : (y : ℝ) - (x : ℝ) ≠ 0 := by
    have : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
    linarith
  have hmul := blockGraph_adjMatrix_mulVec_ones hB hr hxy hinter
  have hdeg_eq : ∀ b : B, ((blockGraph B y).adjMatrix ℝ *ᵥ allOnesVec B) b =
      ((blockGraph B y).degree b : ℝ) := by
    intro b
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, allOnesVec_apply, mul_one,
      Finset.sum_boole]
    rw [SimpleGraph.degree]
    congr 1
    congr 1
    ext b'
    simp [SimpleGraph.mem_neighborFinset]
  have hval : ∀ b : B, ((y : ℝ) - (x : ℝ)) * ((blockGraph B y).degree b : ℝ) =
      (r : ℝ) * (k : ℝ) - ((k : ℝ) - (x : ℝ)) - (x : ℝ) * (#B : ℝ) := by
    intro b
    have hb := congr_fun hmul b
    simp only [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one, hdeg_eq b] at hb
    exact hb
  refine ⟨d, fun b ↦ ?_, hval ⟨b₀, hb₀⟩⟩
  have heq : ((y : ℝ) - (x : ℝ)) * ((blockGraph B y).degree b : ℝ) =
      ((y : ℝ) - (x : ℝ)) * (d : ℝ) := (hval b).trans (hval ⟨b₀, hb₀⟩).symm
  exact Nat.cast_injective (mul_left_cancel₀ hne heq)

/-- Eigenvalue of the block graph `Γ` on `V₁ = blockV1 B`:
`A *ᵥ w = ((r - l - k + x) / (y - x)) • w`.
(This corrects the sign typo `(r - λ - k - x)/(y - x)` in `main.tex:99`.) -/
theorem blockGraph_adjMatrix_on_blockV1 {B : Finset (Finset V)} {v k l r x y : ℕ}
    (hB : B.IsBIBD v k l) (hrpos : 0 < r)
    (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y)
    {w : B → ℝ} (hw : w ∈ blockV1 B) :
    (blockGraph B y).adjMatrix ℝ *ᵥ w =
      (((r : ℝ) - (l : ℝ) - (k : ℝ) + (x : ℝ)) / ((y : ℝ) - (x : ℝ))) • w := by
  have hne : (y : ℝ) - (x : ℝ) ≠ 0 := by
    have : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
    linarith
  have h1 := pointBlockIncidence_transpose_mul_on_blockV1 hB hrpos hr hw
  rw [pointBlockIncidence_transpose_mul hB hxy hinter, add_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, allOnesMatrix_mulVec,
    hw.2, zero_smul, smul_zero, add_zero] at h1
  ext b
  have hb := congr_fun h1 b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
  field_simp [hne]
  linarith

/-- Eigenvalue of the block graph `Γ` on `V₂ = blockV2 B`:
`A *ᵥ w = (-(k - x) / (y - x)) • w`. -/
theorem blockGraph_adjMatrix_on_blockV2 {B : Finset (Finset V)} {v k l x y : ℕ}
    (hB : B.IsBIBD v k l) (hkpos : 0 < k) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y)
    {w : B → ℝ} (hw : w ∈ blockV2 B) :
    (blockGraph B y).adjMatrix ℝ *ᵥ w =
      (-((k : ℝ) - (x : ℝ)) / ((y : ℝ) - (x : ℝ))) • w := by
  have hne : (y : ℝ) - (x : ℝ) ≠ 0 := by
    have : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
    linarith
  have h1 := pointBlockIncidence_transpose_mul_on_blockV2 B hw
  have horth := dotProduct_allOnes_eq_zero_of_mem_blockV2 (fun _ h ↦ hB.card_block h) hkpos hw
  rw [pointBlockIncidence_transpose_mul hB hxy hinter, add_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, allOnesMatrix_mulVec,
    horth, zero_smul, smul_zero, add_zero] at h1
  ext b
  have hb := congr_fun h1 b
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hb ⊢
  field_simp [hne]
  linarith

private lemma adjMatrix_mul_adjMatrix_apply {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) u w = (Fintype.card (G.commonNeighbors u w) : ℝ) := by
  classical
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
  trans ∑ z : W, if G.Adj u z ∧ G.Adj w z then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h1 : G.Adj u z <;> by_cases h2 : G.Adj z w
    · simp [h1, h2, h2.symm]
    · have h2' : ¬ G.Adj w z := fun h ↦ h2 h.symm
      simp [h1, h2, h2']
    · simp [h1, h2]
    · simp [h1, h2]
  · rw [Finset.sum_boole]
    congr 1
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]

/-- **Goethals–Seidel (1970)** (`main.tex:71-72`): the block graph `Γ = blockGraph B y` of a
quasi-symmetric design is strongly regular (`Γ.IsStronglyRegular`). -/
theorem blockGraph_isStronglyRegular {B : Finset (Finset V)} {v k l x y : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y) :
    (blockGraph B y).IsStronglyRegular := by
  have hB : B.IsBIBD v k l := (isQuasiSymmetricDesign_iff.mp hQS).1
  have ⟨hk2, hkv2, _⟩ := hQS.param_bounds
  have hBne : B.Nonempty := hB.nonempty (by omega)
  obtain ⟨r, hlr, _, _, hr⟩ := bibd_exists_replication hB hk2 (by omega)
  obtain ⟨d, hreg, hd⟩ := blockGraph_isRegularOfDegree hB hr hxy hinter hBne
  set A := (blockGraph B y).adjMatrix ℝ
  set ρ₁ : ℝ := ((r : ℝ) - (l : ℝ) - (k : ℝ) + (x : ℝ)) / ((y : ℝ) - (x : ℝ))
  set ρ₂ : ℝ := -((k : ℝ) - (x : ℝ)) / ((y : ℝ) - (x : ℝ))
  set μR : ℝ := ((d : ℝ) - ρ₁) * ((d : ℝ) - ρ₂) / (#B : ℝ)
  have hA1 : A *ᵥ allOnesVec B = (d : ℝ) • allOnesVec B := by
    have hne : (y : ℝ) - (x : ℝ) ≠ 0 := by
      have : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
      linarith
    have hmul := blockGraph_adjMatrix_mulVec_ones hB hr hxy hinter
    ext b
    have hb := congr_fun hmul b
    simp only [Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one] at hb ⊢
    exact mul_left_cancel₀ hne (hb.trans hd.symm)
  have hquad : (A - ρ₁ • (1 : Matrix B B ℝ)) * (A - ρ₂ • (1 : Matrix B B ℝ)) =
      μR • allOnesMatrix B := by
    apply Matrix.ext_of_mulVec_single
    intro b
    obtain ⟨w₀, hw₀, w₁, hw₁, w₂, hw₂, hdec⟩ :=
      blockSpace_decomp hB hlr hr hBne (Pi.single b (1 : ℝ))
    have hfun : ∀ w w' : B → ℝ,
        ((A - ρ₁ • 1) * (A - ρ₂ • 1)) *ᵥ w = (μR • allOnesMatrix B) *ᵥ w →
        ((A - ρ₁ • 1) * (A - ρ₂ • 1)) *ᵥ w' = (μR • allOnesMatrix B) *ᵥ w' →
        ((A - ρ₁ • 1) * (A - ρ₂ • 1)) *ᵥ (w + w') = (μR • allOnesMatrix B) *ᵥ (w + w') := by
      intro w w' hw hw'
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hw, hw']
    rw [hdec]
    apply hfun
    · apply hfun
      · rw [blockV0, Submodule.mem_span_singleton] at hw₀
        obtain ⟨c, rfl⟩ := hw₀
        have hbne : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hBne).ne'
        have hdot : dotProduct (allOnesVec B) (allOnesVec B) = (#B : ℝ) := by simp [dotProduct]
        have hstep2 : (A - ρ₂ • (1 : Matrix B B ℝ)) *ᵥ allOnesVec B =
            ((d : ℝ) - ρ₂) • allOnesVec B := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, hA1, ← sub_smul]
        have hstep1 : (A - ρ₁ • (1 : Matrix B B ℝ)) *ᵥ allOnesVec B =
            ((d : ℝ) - ρ₁) • allOnesVec B := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, hA1, ← sub_smul]
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hstep2,
          Matrix.mulVec_smul, hstep1, smul_smul, smul_smul, Matrix.smul_mulVec,
          allOnesMatrix_mulVec, hdot, smul_smul, smul_smul]
        congr 1
        dsimp only [μR]
        field_simp [hbne]
      · have hAv1 : A *ᵥ w₁ = ρ₁ • w₁ :=
          blockGraph_adjMatrix_on_blockV1 hB (by omega) hr hxy hinter hw₁
        have hstep2 : (A - ρ₂ • (1 : Matrix B B ℝ)) *ᵥ w₁ = (ρ₁ - ρ₂) • w₁ := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, hAv1, ← sub_smul]
        have hstep1 : (A - ρ₁ • (1 : Matrix B B ℝ)) *ᵥ w₁ = 0 := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, hAv1, sub_self]
        rw [← Matrix.mulVec_mulVec, hstep2, Matrix.mulVec_smul, hstep1, smul_zero,
          Matrix.smul_mulVec, allOnesMatrix_mulVec, hw₁.2, zero_smul, smul_zero]
    · have hAv2 : A *ᵥ w₂ = ρ₂ • w₂ :=
        blockGraph_adjMatrix_on_blockV2 hB (by omega) hxy hinter hw₂
      have horth2 := dotProduct_allOnes_eq_zero_of_mem_blockV2
        (fun _ h ↦ hB.card_block h) (by omega) hw₂
      have hstep2 : (A - ρ₂ • (1 : Matrix B B ℝ)) *ᵥ w₂ = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, hAv2, sub_self]
      rw [← Matrix.mulVec_mulVec, hstep2, Matrix.mulVec_zero, Matrix.smul_mulVec,
        allOnesMatrix_mulVec, horth2, zero_smul, smul_zero]
  have hentry : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
      (Fintype.card ((blockGraph B y).commonNeighbors b₁ b₂) : ℝ) -
        (ρ₁ + ρ₂) * A b₁ b₂ = μR := by
    intro b₁ b₂ hne
    have h1 := congr_fun (congr_fun hquad b₁) b₂
    have hexp : ((A - ρ₁ • (1 : Matrix B B ℝ)) * (A - ρ₂ • (1 : Matrix B B ℝ))) b₁ b₂ =
        (A * A) b₁ b₂ - (ρ₁ + ρ₂) * A b₁ b₂ + (ρ₁ * ρ₂) * (1 : Matrix B B ℝ) b₁ b₂ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp] at h1
    simp only [Matrix.one_apply, hne, ite_false, Matrix.smul_apply, allOnesMatrix_apply,
      smul_eq_mul, mul_zero, add_zero, mul_one] at h1
    dsimp only [A] at h1
    rw [adjMatrix_mul_adjMatrix_apply] at h1
    exact h1
  have hadj_const : ∀ b₁ b₂ : B, (blockGraph B y).Adj b₁ b₂ →
      (Fintype.card ((blockGraph B y).commonNeighbors b₁ b₂) : ℝ) = μR + ρ₁ + ρ₂ := by
    intro b₁ b₂ hadj
    have h1 := hentry b₁ b₂ hadj.ne
    have hA : A b₁ b₂ = 1 := by
      change ((blockGraph B y).adjMatrix ℝ) b₁ b₂ = 1
      simp only [SimpleGraph.adjMatrix_apply, hadj, ite_true]
    rw [hA, mul_one] at h1
    linarith
  have hnotadj_const : ∀ b₁ b₂ : B, b₁ ≠ b₂ → ¬ (blockGraph B y).Adj b₁ b₂ →
      (Fintype.card ((blockGraph B y).commonNeighbors b₁ b₂) : ℝ) = μR := by
    intro b₁ b₂ hne hna
    have h1 := hentry b₁ b₂ hne
    have hA : A b₁ b₂ = 0 := by
      change ((blockGraph B y).adjMatrix ℝ) b₁ b₂ = 0
      simp only [SimpleGraph.adjMatrix_apply, hna, ite_false]
    rw [hA, mul_zero, sub_zero] at h1
    exact h1
  have hex_adj : ∃ ℓ : ℕ, ∀ b₁ b₂ : B, (blockGraph B y).Adj b₁ b₂ →
      Fintype.card ((blockGraph B y).commonNeighbors b₁ b₂) = ℓ := by
    by_cases h : ∃ b₁ b₂ : B, (blockGraph B y).Adj b₁ b₂
    · obtain ⟨a₁, a₂, ha⟩ := h
      refine ⟨Fintype.card ((blockGraph B y).commonNeighbors a₁ a₂), fun b₁ b₂ hb ↦ ?_⟩
      exact Nat.cast_injective ((hadj_const b₁ b₂ hb).trans (hadj_const a₁ a₂ ha).symm)
    · exact ⟨0, fun b₁ b₂ hb ↦ (h ⟨b₁, b₂, hb⟩).elim⟩
  have hex_notadj : ∃ μ : ℕ, Pairwise fun b₁ b₂ : B ↦ ¬ (blockGraph B y).Adj b₁ b₂ →
      Fintype.card ((blockGraph B y).commonNeighbors b₁ b₂) = μ := by
    by_cases h : ∃ b₁ b₂ : B, b₁ ≠ b₂ ∧ ¬ (blockGraph B y).Adj b₁ b₂
    · obtain ⟨a₁, a₂, hne, ha⟩ := h
      refine ⟨Fintype.card ((blockGraph B y).commonNeighbors a₁ a₂), fun b₁ b₂ hne' hb ↦ ?_⟩
      exact Nat.cast_injective
        ((hnotadj_const b₁ b₂ hne' hb).trans (hnotadj_const a₁ a₂ hne ha).symm)
    · exact ⟨0, fun b₁ b₂ hne' hb ↦ (h ⟨b₁, b₂, hne', hb⟩).elim⟩
  obtain ⟨ℓ, hℓ⟩ := hex_adj
  obtain ⟨μ, hμ⟩ := hex_notadj
  exact ⟨#B, d, ℓ, μ, ⟨Fintype.card_coe B, hreg, hℓ, hμ⟩⟩

end GoethalsSeidel

section PairBlockMatrixAndPartA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M *ᵥ 1 = l • 1` for any `(v, k, l)`-BIBD. -/
lemma pairBlockIncidence_mulVec_ones {B : Finset (Finset V)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) :
    pairBlockIncidence B *ᵥ allOnesVec B = (l : ℝ) • allOnesVec {P : Finset V // #P = 2} := by
  ext P
  simp only [Matrix.mulVec, dotProduct, pairBlockIncidence_apply, allOnesVec_apply, mul_one,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_boole]
  congr 1
  rw [card_subtype_filter_eq B (fun b ↦ P.1 ⊆ b), hB.card_filter_subset_eq P.2]

/-- `Mᵀ *ᵥ 1 = (k.choose 2) • 1` when every block has size `k`. -/
lemma pairBlockIncidence_transpose_mulVec_ones {B : Finset (Finset V)} {k : ℕ}
    (hk : ∀ β ∈ B, #β = k) :
    (pairBlockIncidence B)ᵀ *ᵥ allOnesVec {P : Finset V // #P = 2} =
      (k.choose 2 : ℝ) • allOnesVec B := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pairBlockIncidence_apply,
    allOnesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_boole]
  have hcard : #(Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ P.1 ⊆ b.1) =
      #(b.1.powersetCard 2) := by
    refine Finset.card_bij (fun P _ ↦ P.1) ?_ ?_ ?_
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      exact mem_powersetCard.mpr ⟨hP, P.2⟩
    · intro P₁ _ P₂ _ h
      exact Subtype.ext h
    · intro S hS
      rw [mem_powersetCard] at hS
      exact ⟨⟨S, hS.2⟩, by simp [hS.1], rfl⟩
  rw [hcard, card_powersetCard, hk b.1 b.2]

/-- Cameron's identity (`main.tex:134`): `Mᵀ *ᵥ f_x = (k - 1) • g_x` (written `f_x M = (k - 1) g_x`
in row-vector notation). -/
theorem pairBlockIncidence_transpose_mulVec_pairPointIndicator {B : Finset (Finset V)} {k : ℕ}
    (hk : ∀ β ∈ B, #β = k) (x : V) :
    (pairBlockIncidence B)ᵀ *ᵥ pairPointIndicator x =
      ((k - 1 : ℕ) : ℝ) • blockPointIndicator B x := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pairBlockIncidence_apply,
    pairPointIndicator_apply, Pi.smul_apply, blockPointIndicator_apply, smul_eq_mul]
  trans ∑ P : {P : Finset V // #P = 2}, if x ∈ P.1 ∧ P.1 ⊆ b.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases h1 : P.1 ⊆ b.1 <;> by_cases h2 : x ∈ P.1 <;> simp [h1, h2]
  · rw [Finset.sum_boole]
    by_cases hxb : x ∈ b.1
    · simp only [hxb, ite_true, mul_one]
      have hcard : #(b.1.erase x) =
          #(Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ x ∈ P.1 ∧ P.1 ⊆ b.1) := by
        refine Finset.card_bij
          (fun y hy ↦ ⟨{x, y}, card_pair (mem_erase.mp hy).1.symm⟩) ?_ ?_ ?_
        · intro y hy
          rw [mem_erase] at hy
          simp only [mem_filter, mem_univ, mem_insert, true_or, insert_subset_iff,
            singleton_subset_iff, hxb, hy.2, and_self]
        · intro y₁ hy₁ y₂ hy₂ heq
          rw [mem_erase] at hy₁ hy₂
          have hset : ({x, y₁} : Finset V) = {x, y₂} := congr_arg Subtype.val heq
          have hmem : y₁ ∈ ({x, y₂} : Finset V) := by
            rw [← hset]; simp
          simp only [mem_insert, mem_singleton] at hmem
          exact hmem.resolve_left hy₁.1
        · intro P hP
          simp only [mem_filter, mem_univ, true_and] at hP
          have hce : #(P.1.erase x) = 1 := by rw [card_erase_of_mem hP.1, P.2]
          obtain ⟨y, hy⟩ := card_eq_one.mp hce
          have hy_mem : y ∈ P.1.erase x := by rw [hy]; exact mem_singleton_self y
          rw [mem_erase] at hy_mem
          refine ⟨y, mem_erase.mpr ⟨hy_mem.1, hP.2 hy_mem.2⟩, Subtype.ext ?_⟩
          change ({x, y} : Finset V) = P.1
          rw [← insert_erase hP.1, hy]
      rw [← hcard, card_erase_of_mem hxb, hk b.1 b.2]
    · simp only [hxb, ite_false, mul_zero, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro P _ hP
      exact hxb (hP.2 hP.1)

/-- Entrywise formula for `Mᵀ * M`: the `(b₁, b₂)` entry is `(#(b₁ ∩ b₂)).choose 2`. -/
lemma pairBlockIncidence_transpose_mul_apply (B : Finset (Finset V)) (b₁ b₂ : B) :
    ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) b₁ b₂ =
      ((#(b₁.1 ∩ b₂.1)).choose 2 : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pairBlockIncidence_apply]
  trans ∑ P : {P : Finset V // #P = 2}, if P.1 ⊆ b₁.1 ∩ b₂.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases h1 : P.1 ⊆ b₁.1 <;> by_cases h2 : P.1 ⊆ b₂.1 <;>
      simp [h1, h2, subset_inter_iff]
  · rw [Finset.sum_boole]
    have hcard : #(Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ P.1 ⊆ b₁.1 ∩ b₂.1) =
        #((b₁.1 ∩ b₂.1).powersetCard 2) := by
      refine Finset.card_bij (fun P _ ↦ P.1) ?_ ?_ ?_
      · intro P hP
        simp only [mem_filter, mem_univ, true_and] at hP
        exact mem_powersetCard.mpr ⟨hP, P.2⟩
      · intro P₁ _ P₂ _ h
        exact Subtype.ext h
      · intro S hS
        rw [mem_powersetCard] at hS
        exact ⟨⟨S, hS.2⟩, mem_filter.mpr ⟨mem_univ _, hS.1⟩, rfl⟩
    rw [hcard, card_powersetCard]

/-- Cameron's key identity (`main.tex:103`):
`Mᵀ * M = (k.choose 2) I + (y.choose 2) A + (x.choose 2) (J - I - A)`. -/
theorem pairBlockIncidence_transpose_mul {B : Finset (Finset V)} {v k l x y : ℕ}
    (hB : B.IsBIBD v k l) (hxy : x < y)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y) :
    (pairBlockIncidence B)ᵀ * pairBlockIncidence B =
      (k.choose 2 : ℝ) • (1 : Matrix B B ℝ) +
        (y.choose 2 : ℝ) • (blockGraph B y).adjMatrix ℝ +
        (x.choose 2 : ℝ) •
          (allOnesMatrix B - (1 : Matrix B B ℝ) - (blockGraph B y).adjMatrix ℝ) := by
  ext b₁ b₂
  rw [pairBlockIncidence_transpose_mul_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, blockGraph_adj, allOnesMatrix_apply, smul_eq_mul]
  by_cases h : b₁ = b₂
  · subst h
    simp [hB.card_block b₁.2]
  · simp only [h, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
    rcases hinter b₁ b₂ h with hx | hy
    · simp [hx, hxy.ne]
    · simp [hy]

private lemma two_mul_choose_two_cast (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' hdvd
  rcases n with _ | n
  · simp
  · have hcast : (2 * (n + 1).choose 2 : ℝ) = ((n + 1) * n : ℝ) := by
      exact_mod_cast h
    push_cast at hcast ⊢
    linarith

/-- Eliminated identity expressing `2 • (Mᵀ * M)` directly in terms of `I`, `Nᵀ * N`, and `J`:
`2 • (Mᵀ * M) = (k - x)(k - y) I + (y + x - 1) (Nᵀ * N) - (x * y) J`. -/
theorem two_smul_pairBlockIncidence_transpose_mul {B : Finset (Finset V)} {v k l x y : ℕ}
    (hB : B.IsBIBD v k l)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y) :
    (2 : ℝ) • ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) =
      (((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ))) • (1 : Matrix B B ℝ) +
        ((y : ℝ) + (x : ℝ) - 1) • ((pointBlockIncidence B)ᵀ * pointBlockIncidence B) -
        ((x : ℝ) * (y : ℝ)) • allOnesMatrix B := by
  ext b₁ b₂
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnesMatrix_apply, smul_eq_mul, pairBlockIncidence_transpose_mul_apply,
    pointBlockIncidence_transpose_mul_apply, two_mul_choose_two_cast]
  by_cases h : b₁ = b₂
  · subst h
    simp only [ite_true, inter_self, hB.card_block b₁.2, mul_one]
    ring
  · simp only [h, ite_false, mul_zero, zero_add, mul_one]
    rcases hinter b₁ b₂ h with hx | hy
    · rw [hx]; ring
    · rw [hy]; ring

/-- Eigenvalue of `Mᵀ * M` on `V₀ = span {1}`:
`(Mᵀ * M) *ᵥ 1 = (l * k.choose 2) • 1`. -/
theorem pairBlockIncidence_transpose_mul_on_blockV0 {B : Finset (Finset V)} {v k l : ℕ}
    (hB : B.IsBIBD v k l) {w : B → ℝ} (hw : w ∈ blockV0 B) :
    ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) *ᵥ w =
      ((l : ℝ) * (k.choose 2 : ℝ)) • w := by
  rw [blockV0, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, pairBlockIncidence_mulVec_ones hB,
    Matrix.mulVec_smul, pairBlockIncidence_transpose_mulVec_ones (fun _ h ↦ hB.card_block h),
    smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Eigenvalue of `Mᵀ * M` on `V₁ = blockV1 B`:
`(Mᵀ * M) *ᵥ w = (((k - x)(k - y) + (y + x - 1)(r - l)) / 2) • w`. -/
theorem pairBlockIncidence_transpose_mul_on_blockV1 {B : Finset (Finset V)} {v k l r x y : ℕ}
    (hB : B.IsBIBD v k l) (hrpos : 0 < r) (hr : ∀ p : V, #(B.filter (p ∈ ·)) = r)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y)
    {w : B → ℝ} (hw : w ∈ blockV1 B) :
    ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) *ᵥ w =
      ((((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) +
        ((y : ℝ) + (x : ℝ) - 1) * ((r : ℝ) - (l : ℝ))) / 2) • w := by
  have h1 := congr_arg (fun A ↦ A *ᵥ w) (two_smul_pairBlockIncidence_transpose_mul hB hinter)
  rw [smul_mulVec, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, allOnesMatrix_mulVec, hw.2, zero_smul, smul_zero, sub_zero,
    pointBlockIncidence_transpose_mul_on_blockV1 hB hrpos hr hw, smul_smul, ← add_smul] at h1
  ext b
  have hb := congr_fun h1 b
  simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
  linarith

/-- Eigenvalue of `Mᵀ * M` on `V₂ = blockV2 B` (`main.tex:113-114`):
`(Mᵀ * M) *ᵥ w = ((k - x)(k - y) / 2) • w`. -/
theorem pairBlockIncidence_transpose_mul_on_blockV2 {B : Finset (Finset V)} {v k l x y : ℕ}
    (hB : B.IsBIBD v k l) (hkpos : 0 < k)
    (hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → #(b₁.1 ∩ b₂.1) = x ∨ #(b₁.1 ∩ b₂.1) = y)
    {w : B → ℝ} (hw : w ∈ blockV2 B) :
    ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) *ᵥ w =
      (((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) / 2) • w := by
  have h1 := congr_arg (fun A ↦ A *ᵥ w) (two_smul_pairBlockIncidence_transpose_mul hB hinter)
  have horth := dotProduct_allOnes_eq_zero_of_mem_blockV2 (fun _ h ↦ hB.card_block h) hkpos hw
  rw [smul_mulVec, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, allOnesMatrix_mulVec, horth, zero_smul, smul_zero, sub_zero,
    pointBlockIncidence_transpose_mul_on_blockV2 B hw, smul_zero, add_zero] at h1
  ext b
  have hb := congr_fun h1 b
  simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
  linarith

/-- In a quasi-symmetric design, the pair-block incidence matrix `M` has trivial kernel
(`M *ᵥ w = 0 → w = 0`), hence full column rank `#B`. -/
theorem pairBlockIncidence_mulVec_injective {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) :
    Function.Injective (pairBlockIncidence B).mulVec := by
  have hB : B.IsBIBD v k l := (isQuasiSymmetricDesign_iff.mp hQS).1
  have ⟨hk2, hkv2, _⟩ := hQS.param_bounds
  have hBne : B.Nonempty := hB.nonempty (by omega)
  obtain ⟨r, hlr, _, _, hr⟩ := bibd_exists_replication hB hk2 (by omega)
  obtain ⟨x, y, hxy, hyk, _, hinter⟩ := hQS.exists_inter_sizes
  intro u₁ u₂ hu
  suffices hzero : ∀ w : B → ℝ, pairBlockIncidence B *ᵥ w = 0 → w = 0 by
    have := hzero (u₁ - u₂) (by rw [Matrix.mulVec_sub, hu, sub_self])
    exact sub_eq_zero.mp this
  intro w hw
  have hMtM : ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) *ᵥ w = 0 := by
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  obtain ⟨w₀, hw₀, w₁, hw₁, w₂, hw₂, hdec⟩ := blockSpace_decomp hB hlr hr hBne w
  have hdot : dotProduct w (((pairBlockIncidence B)ᵀ * pairBlockIncidence B) *ᵥ w) = 0 := by
    rw [hMtM, dotProduct_zero]
  set μ₀ : ℝ := (l : ℝ) * (k.choose 2 : ℝ)
  set μ₁ : ℝ := (((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) +
    ((y : ℝ) + (x : ℝ) - 1) * ((r : ℝ) - (l : ℝ))) / 2
  set μ₂ : ℝ := ((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) / 2
  have hμ₀ : 0 < μ₀ := by
    have hl : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hB.pos
    have hkch : (0 : ℝ) < (k.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk2)
    positivity
  have hkx : (0 : ℝ) < (k : ℝ) - (x : ℝ) := by
    have : (x : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  have hky : (0 : ℝ) < (k : ℝ) - (y : ℝ) := by
    have : (y : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hyk
    linarith
  have hμ₂ : 0 < μ₂ := by positivity
  have hμ₁ : 0 < μ₁ := by
    have hyx1 : (0 : ℝ) ≤ (y : ℝ) + (x : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      linarith
    have hrl : (0 : ℝ) ≤ (r : ℝ) - (l : ℝ) := by
      have : (l : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hlr.le
      linarith
    have hprod : 0 ≤ ((y : ℝ) + (x : ℝ) - 1) * ((r : ℝ) - (l : ℝ)) := mul_nonneg hyx1 hrl
    have hprod2 : 0 < ((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) := mul_pos hkx hky
    dsimp only [μ₁]
    linarith
  have h01 : dotProduct w₀ w₁ = 0 := by
    rw [blockV0, Submodule.mem_span_singleton] at hw₀
    obtain ⟨c, rfl⟩ := hw₀
    rw [smul_dotProduct, hw₁.2, smul_zero]
  have h02 : dotProduct w₀ w₂ = 0 := by
    rw [blockV0, Submodule.mem_span_singleton] at hw₀
    obtain ⟨c, rfl⟩ := hw₀
    rw [smul_dotProduct,
      dotProduct_allOnes_eq_zero_of_mem_blockV2 (fun _ h ↦ hB.card_block h) (by omega) hw₂,
      smul_zero]
  have h12 : dotProduct w₁ w₂ = 0 :=
    dotProduct_eq_zero_of_mem_blockV01_of_mem_blockV2 hw₁.1 hw₂
  have hsum_eig : ((pairBlockIncidence B)ᵀ * pairBlockIncidence B) *ᵥ w =
      μ₀ • w₀ + μ₁ • w₁ + μ₂ • w₂ := by
    rw [hdec, Matrix.mulVec_add, Matrix.mulVec_add,
      pairBlockIncidence_transpose_mul_on_blockV0 hB hw₀,
      pairBlockIncidence_transpose_mul_on_blockV1 hB (by omega) hr hinter hw₁,
      pairBlockIncidence_transpose_mul_on_blockV2 hB (by omega) hinter hw₂]
  have hquad : μ₀ * dotProduct w₀ w₀ + μ₁ * dotProduct w₁ w₁ + μ₂ * dotProduct w₂ w₂ = 0 := by
    rw [hsum_eig, hdec] at hdot
    have h10 : dotProduct w₁ w₀ = 0 := by rw [dotProduct_comm, h01]
    have h20 : dotProduct w₂ w₀ = 0 := by rw [dotProduct_comm, h02]
    have h21 : dotProduct w₂ w₁ = 0 := by rw [dotProduct_comm, h12]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
      h01, h02, h12, h10, h20, h21, add_zero, zero_add] at hdot
    exact hdot
  have hnn0 : 0 ≤ dotProduct w₀ w₀ := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (w₀ b)
  have hnn1 : 0 ≤ dotProduct w₁ w₁ := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (w₁ b)
  have hnn2 : 0 ≤ dotProduct w₂ w₂ := Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (w₂ b)
  have hz0 : dotProduct w₀ w₀ = 0 := by nlinarith
  have hz1 : dotProduct w₁ w₁ = 0 := by nlinarith
  have hz2 : dotProduct w₂ w₂ = 0 := by nlinarith
  have eq0 : ∀ u : B → ℝ, dotProduct u u = 0 → u = 0 := fun u hu ↦ by
    ext b
    have hb : u b * u b = 0 := by
      have hle : u b * u b ≤ ∑ b' : B, u b' * u b' :=
        Finset.single_le_sum (fun b' _ ↦ mul_self_nonneg (u b')) (mem_univ b)
      have hge : 0 ≤ u b * u b := mul_self_nonneg (u b)
      dsimp only [dotProduct] at hu
      linarith
    exact mul_self_eq_zero.mp hb
  rw [hdec, eq0 w₀ hz0, eq0 w₁ hz1, eq0 w₂ hz2, add_zero, add_zero]

/-- **Cameron's Proof of Part (a)** (`main.tex:83-84, 96-114`):
A quasi-symmetric design on `v` points has at most `v.choose 2` blocks. -/
theorem quasiSymmetric_card_le_choose_two {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) :
    #B ≤ v.choose 2 := by
  have hB : B.IsBIBD v k l := (isQuasiSymmetricDesign_iff.mp hQS).1
  have hinj : Function.Injective (Matrix.toLin' (pairBlockIncidence B)) := by
    intro u₁ u₂ hu
    exact pairBlockIncidence_mulVec_injective hQS hu
  have hrank : Module.finrank ℝ (B → ℝ) ≤ Module.finrank ℝ ({P : Finset V // #P = 2} → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
    SimpleGraph.card_finset_card_eq 2, hB.card_ground] at hrank
  exact hrank

end PairBlockMatrixAndPartA

end Papers.arxiv_2101_01946
