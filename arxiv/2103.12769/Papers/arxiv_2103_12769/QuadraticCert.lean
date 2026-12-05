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

public import Papers.arxiv_2103_12769.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Certificates, Hessian Positivity, and Rooted-Tree Canonicalization

Formalization of Section 5 (`main.tex:676-729`) of Bozóki, Domokos, Kovács, and Regős,
*Mono-monostatic polyhedra with uniform point masses have at least 8 vertices* (`arXiv:2103.12769`).

## Main declarations

- `eliminatedVec`, `weightedShadowForm`, `no_balanced_solution_of_pos_weightedShadowForm`
- `twoShadowQuadMatrix`, `shadowQuadMatrix`, `two_mul_weightedShadowForm_eq_quadForm`,
  `quadForm_pos_of_posDef`, `weightedShadowForm_pos_of_posDef`
- `FreeIdx3D`, `embed3D`, `reducedShadowFunc3D`, `shadowHessian3D`, `shadowGrad3D`,
  `posDef_shadowQuadMatrix_iff_hessian_posDef_and_min_pos`, `reducedShadowFunc3D_pos_lower_bound`
- `checkSchurPD`, `quadForm_pos_of_checkSchurPD`, `matrix_posDef_of_checkSchurPD`,
  `twoShadowQuadList`, `no_balanced_solution_of_checkSchurPD`
- `RTree`, `allSortedRTrees`, `mem_allSortedRTrees_of_isSorted`, `RTree.toParentList`,
  `exists_perm_eq_sorted_tree`, `checkCertForTree`, `no_balanced_solution_of_cert_all_trees`
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Matrix

/-! ### 1. Eliminated vertex vector and weighted shadowing quadratic form -/

/-- Eliminated vertex configuration (`rVk-espressed`): sets `r_m = -∑ a : Fin m, r a`. -/
def eliminatedVec {E : Type*} [AddCommGroup E] {m : ℕ} (r : Fin m → E) : Fin (m + 1) → E :=
  fun i ↦ if h : i.val < m then r ⟨i.val, h⟩ else -∑ a : Fin m, r a

@[simp] theorem eliminatedVec_castSucc {E : Type*} [AddCommGroup E] {m : ℕ} (r : Fin m → E)
    (a : Fin m) : eliminatedVec r a.castSucc = r a := by simp [eliminatedVec, a.isLt]

@[simp] theorem eliminatedVec_last {E : Type*} [AddCommGroup E] {m : ℕ} (r : Fin m → E) :
    eliminatedVec r (Fin.last m) = -∑ a : Fin m, r a := by simp [eliminatedVec]

/-- The eliminated configuration always sums to zero. -/
theorem sum_eliminatedVec_eq_zero {E : Type*} [AddCommGroup E] {m : ℕ} (r : Fin m → E) :
    ∑ i : Fin (m + 1), eliminatedVec r i = 0 := by rw [Fin.sum_univ_castSucc]; simp

/-- Any zero-sum configuration `v` equals `eliminatedVec` applied to its first `m` entries. -/
theorem eliminatedVec_of_sum_eq_zero {E : Type*} [AddCommGroup E] {m : ℕ} {v : Fin (m + 1) → E}
    (hsum : ∑ i : Fin (m + 1), v i = 0) : eliminatedVec (fun a : Fin m ↦ v a.castSucc) = v := by
  funext i; refine Fin.lastCases ?_ (fun _ ↦ by simp) i
  rw [eliminatedVec_last]; rw [Fin.sum_univ_castSucc] at hsum
  exact (eq_neg_of_add_eq_zero_right hsum).symm

/-- Weighted shadowing quadratic form (`function-f`). -/
def weightedShadowForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℝ) (r : Fin m → E) : ℝ :=
  ∑ i : Fin (m + 1),
    if 0 < i.val then c i * ⟪eliminatedVec r i - eliminatedVec r (parent i), eliminatedVec r i⟫
    else 0

/-- Unsolvability criterion (`main.tex:700-703`). -/
theorem no_balanced_solution_of_pos_weightedShadowForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m)
    (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℝ)
    (hc : ∀ i : Fin (m + 1), 0 < i.val → 0 < c i)
    (hpos : ∀ r : Fin m → E, r ⟨0, hm⟩ ≠ 0 → 0 < weightedShadowForm parent c r) :
    ¬ ∃ v : Fin (m + 1) → E, v ⟨0, Nat.lt_succ_of_lt hm⟩ ≠ 0 ∧ (∑ i : Fin (m + 1), v i = 0) ∧
        ∀ i : Fin (m + 1), 0 < i.val → WeakVertexShadows (v i) (v (parent i)) := by
  rintro ⟨v, hv0, hsum, hsh⟩; have hgt := hpos (fun a ↦ v a.castSucc) hv0
  have hle : weightedShadowForm parent c (fun a ↦ v a.castSucc) ≤ 0 := by
    unfold weightedShadowForm; rw [eliminatedVec_of_sum_eq_zero hsum]
    exact Finset.sum_nonpos fun i _ ↦ by
      split_ifs with hi; exacts [mul_nonpos_of_nonneg_of_nonpos (hc i hi).le (hsh i hi), le_rfl]
  linarith

/-! ### 2. Integer quadratic matrix, 3D reduced function `f`, and Hessian `Hf` -/

/-- Exact integer matrix `2 * M_{parent, c}` representing twice `weightedShadowForm`. -/
def twoShadowQuadMatrix {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun a b ↦
    (if 0 < a.val ∧ a = b then 2 * c a.castSucc else 0)
    - (if 0 < a.val ∧ (parent a.castSucc).val = b.val then c a.castSucc else 0)
    - (if 0 < b.val ∧ (parent b.castSucc).val = a.val then c b.castSucc else 0)
    + c (Fin.last m) * (2 + (if (parent (Fin.last m)).val = a.val then 1 else 0)
                          + (if (parent (Fin.last m)).val = b.val then 1 else 0))

/-- Symmetry of `twoShadowQuadMatrix`. -/
theorem twoShadowQuadMatrix_symm {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1))
    (c : Fin (m + 1) → ℤ) : (twoShadowQuadMatrix parent c).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, twoShadowQuadMatrix, Matrix.of_apply]
  by_cases h : a = b <;> [subst h; simp [h, Ne.symm h]] <;> ring

/-- Real symmetric quadratic-form matrix `M_{parent, c} = (1 / 2) • twoShadowQuadMatrix`. -/
noncomputable def shadowQuadMatrix {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1))
    (c : Fin (m + 1) → ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  ((1 : ℝ) / 2) • (twoShadowQuadMatrix parent c).map Int.cast

/-- Symmetry of `shadowQuadMatrix`. -/
theorem shadowQuadMatrix_isSymm {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1))
    (c : Fin (m + 1) → ℤ) : (shadowQuadMatrix parent c).IsSymm := by
  ext a b; have hs := congrFun (congrFun (twoShadowQuadMatrix_symm parent c) a) b
  simp only [Matrix.transpose_apply] at hs; simp [shadowQuadMatrix, hs]

private lemma sum_ite_val {m : ℕ} {f : Fin m → ℝ} {k : ℕ} (hk : k < m) :
    ∑ b : Fin m, (if k = b.val then f b else 0) = f ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩] <;> simp +contextual [Fin.ext_iff, eq_comm]

/-- Exact separation of `2 * weightedShadowForm` into `twoShadowQuadMatrix` and Gram products. -/
theorem two_mul_weightedShadowForm_eq_quadForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val)
    (c : Fin (m + 1) → ℤ) (r : Fin m → E) :
    2 * weightedShadowForm parent (fun i ↦ (c i : ℝ)) r =
      ∑ a : Fin m, ∑ b : Fin m, ((twoShadowQuadMatrix parent c a b : ℤ) : ℝ) * ⟪r a, r b⟫ := by
  cases m with
  | zero => simp [weightedShadowForm]
  | succ k =>
      have hpm : (parent (Fin.last (k + 1))).val < k + 1 := hpar _ (Nat.succ_pos k)
      have hoff : ∀ a : Fin (k + 1),
          ∑ b, (if 0 < a.val ∧ (parent a.castSucc).val = b.val then (c a.castSucc : ℝ) else 0) *
            ⟪r a, r b⟫ = if 0 < a.val then
              (c a.castSucc : ℝ) * ⟪r a, eliminatedVec r (parent a.castSucc)⟫ else 0 := fun a ↦ by
        by_cases ha : 0 < a.val
        · have hp : (parent a.castSucc).val < k + 1 := lt_trans (hpar a.castSucc ha) a.isLt
          simp only [ha, true_and, ite_mul, zero_mul, eliminatedVec, hp, ↓reduceDIte]
          exact sum_ite_val hp
        · simp [ha]
      have h2 : ∑ a, ∑ b, ((c (Fin.last (k + 1)) : ℝ) *
          if (parent (Fin.last (k + 1))).val = a.val then 1 else 0) * ⟪r a, r b⟫ =
          (c (Fin.last (k + 1)) : ℝ) * ⟪r ⟨_, hpm⟩, ∑ b, r b⟫ := by
        trans ∑ a, if (parent (Fin.last (k + 1))).val = a.val then
          (c (Fin.last (k + 1)) : ℝ) * ⟪r a, ∑ b, r b⟫ else 0
        · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [inner_sum, ← Finset.mul_sum]
        · exact sum_ite_val hpm
      have hdiag : ∑ a, ∑ b, (if 0 < a.val ∧ a = b then 2 * (c a.castSucc : ℝ) else 0) *
          ⟪r a, r b⟫ = ∑ a, if 0 < a.val then 2 * (c a.castSucc : ℝ) * ⟪r a, r a⟫ else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by by_cases ha : 0 < a.val <;> simp [ha]
      have hoff' : ∑ a, ∑ b, (if 0 < b.val ∧ (parent b.castSucc).val = a.val then
          (c b.castSucc : ℝ) else 0) * ⟪r a, r b⟫ = ∑ b, if 0 < b.val then
            (c b.castSucc : ℝ) * ⟪r b, eliminatedVec r (parent b.castSucc)⟫ else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by
          rw [← hoff b]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
      have h1 : ∑ a, ∑ b, (c (Fin.last (k + 1)) : ℝ) * 2 * ⟪r a, r b⟫ =
          2 * (c (Fin.last (k + 1)) : ℝ) * ⟪∑ a, r a, ∑ b, r b⟫ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← inner_sum, ← sum_inner]; ring
      have h3 : ∑ a, ∑ b, ((c (Fin.last (k + 1)) : ℝ) *
          if (parent (Fin.last (k + 1))).val = b.val then 1 else 0) * ⟪r a, r b⟫ =
          (c (Fin.last (k + 1)) : ℝ) * ⟪r ⟨_, hpm⟩, ∑ b, r b⟫ := by
        rw [Finset.sum_comm, ← h2]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
      simp only [twoShadowQuadMatrix, Matrix.of_apply, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, apply_ite Int.cast, Int.cast_zero, Int.cast_one, add_mul, sub_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hoff]
      rw [hdiag, hoff', h1, h2, h3]; unfold weightedShadowForm
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      simp only [Fin.val_last, Nat.succ_pos, ↓reduceIte, Fin.val_castSucc, eliminatedVec_castSucc,
        eliminatedVec_last, ← Finset.sum_sub_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ ?_) ?_
      · split_ifs
        · rw [inner_sub_left, real_inner_comm (eliminatedVec r (parent a.castSucc)) (r a)]; ring
        · ring
      · rw [show eliminatedVec r (parent (Fin.last (k + 1))) = r ⟨_, hpm⟩ by
          simp [eliminatedVec, hpm]]
        simp only [inner_sub_left, inner_neg_left, inner_neg_right]; ring

/-- Quadratic-matrix form of `weightedShadowForm` via `shadowQuadMatrix`. -/
theorem weightedShadowForm_eq_quadForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (r : Fin m → E) :
    weightedShadowForm parent (fun i ↦ (c i : ℝ)) r =
      ∑ a : Fin m, ∑ b : Fin m, shadowQuadMatrix parent c a b * ⟪r a, r b⟫ := by
  have h := two_mul_weightedShadowForm_eq_quadForm parent hpar c r
  have h2 : ∑ a, ∑ b, shadowQuadMatrix parent c a b * ⟪r a, r b⟫ =
      ((1 : ℝ) / 2) * ∑ a, ∑ b, ((twoShadowQuadMatrix parent c a b : ℤ) : ℝ) * ⟪r a, r b⟫ := by
    simp [shadowQuadMatrix, Finset.mul_sum, mul_assoc]
  linarith

/-- Positive definiteness of `M` implies positivity of its Gram form in any inner product space. -/
theorem quadForm_pos_of_posDef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {r : Fin n → E} (hr : r ≠ 0) :
    0 < ∑ a : Fin n, ∑ b : Fin n, M a b * ⟪r a, r b⟫ := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range r)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range r)
  let e := stdOrthonormalBasis ℝ S
  let cs : Fin (Module.finrank ℝ S) → Fin n → ℝ :=
    fun k a ↦ e.repr ⟨r a, Submodule.subset_span ⟨a, rfl⟩⟩ k
  have hinner : ∀ a b : Fin n, ⟪r a, r b⟫ = ∑ k, cs k a * cs k b := fun a b ↦ by
    have hin := e.repr.inner_map_map
      ⟨r a, Submodule.subset_span ⟨a, rfl⟩⟩ ⟨r b, Submodule.subset_span ⟨b, rfl⟩⟩
    rw [PiLp.inner_apply] at hin; simpa [cs, mul_comm] using hin.symm
  have hrew : ∑ a, ∑ b, M a b * ⟪r a, r b⟫ = ∑ k, star (cs k) ⬝ᵥ (M *ᵥ cs k) := by
    calc ∑ a, ∑ b, M a b * ⟪r a, r b⟫
        = ∑ a, ∑ k, ∑ b, M a b * (cs k a * cs k b) := Finset.sum_congr rfl fun a _ ↦ by
            simp_rw [hinner, Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ k, ∑ a, ∑ b, M a b * (cs k a * cs k b) := Finset.sum_comm
      _ = ∑ k, star (cs k) ⬝ᵥ (M *ᵥ cs k) := Finset.sum_congr rfl fun _ _ ↦ by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; obtain ⟨a₀, ha₀⟩ : ∃ a₀, r a₀ ≠ 0 := by by_contra h; push Not at h; exact hr (funext h)
  have hne : e.repr ⟨r a₀, Submodule.subset_span ⟨a₀, rfl⟩⟩ ≠ 0 := fun hz ↦ ha₀ (by simpa using hz)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, cs k₀ a₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (by ext k; exact h k)
  exact Finset.sum_pos' (fun k _ ↦ hM.posSemidef.dotProduct_mulVec_nonneg (cs k))
    ⟨k₀, Finset.mem_univ k₀, hM.dotProduct_mulVec_pos (fun hz ↦ hk₀ (congrFun hz a₀))⟩

/-- Positivity of `weightedShadowForm` for nonzero `r` when `shadowQuadMatrix` is `PosDef`. -/
theorem weightedShadowForm_pos_of_posDef
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (hM : (shadowQuadMatrix parent c).PosDef) {r : Fin m → E} (hr : r ≠ 0) :
    0 < weightedShadowForm parent (fun i ↦ (c i : ℝ)) r := by
  rw [weightedShadowForm_eq_quadForm parent hpar c r]; exact quadForm_pos_of_posDef hM hr

/-! #### 3D `(3V - 7)`-variable quadratic function `f` (`function-f`) and Hessian `Hf` -/

/-- Index type of the `3V - 7 = (m - 1) + (m - 1) + (m - 2)` free coordinates in `ℝ³`. -/
abbrev FreeIdx3D (m : ℕ) : Type := Fin (m - 1) ⊕ Fin (m - 1) ⊕ Fin (m - 2)

/-- Exact count `3V - 7` of free coordinates for `V = m + 1` vertices (`m ≥ 2`). -/
theorem card_freeIdx3D {m : ℕ} (hm : 2 ≤ m) : Fintype.card (FreeIdx3D m) = 3 * (m + 1) - 7 := by
  simp only [FreeIdx3D, Fintype.card_sum, Fintype.card_fin]; omega

/-- Index shift `k ↦ k + 1` embedding `Fin (m - 1)` into `Fin m`. -/
def shift1 {m : ℕ} (hm : 2 ≤ m) : Fin (m - 1) → Fin m := fun k ↦ ⟨k.val + 1, by omega⟩

/-- Index shift `k ↦ k + 2` embedding `Fin (m - 2)` into `Fin m`. -/
def shift2 {m : ℕ} (hm : 2 ≤ m) : Fin (m - 2) → Fin m := fun k ↦ ⟨k.val + 2, by omega⟩

/-- Embedding into `ℝ³` enforcing `r 0 = (1, 0, 0)` and `(r 1)_2 = 0` (`43`). -/
noncomputable def embed3D {m : ℕ} (hm : 2 ≤ m) (x : FreeIdx3D m → ℝ) :
    Fin m → EuclideanSpace ℝ (Fin 3) :=
  fun a ↦ WithLp.toLp 2
    ![if h : a.val = 0 then 1 else x (Sum.inl ⟨a.val - 1, by omega⟩),
      if h : a.val = 0 then 0 else x (Sum.inr (Sum.inl ⟨a.val - 1, by omega⟩)),
      if h : a.val < 2 then 0 else x (Sum.inr (Sum.inr ⟨a.val - 2, by omega⟩))]

/-- First normalized vertex vector equals `(1, 0, 0)`. -/
theorem embed3D_zero {m : ℕ} (hm : 2 ≤ m) (x : FreeIdx3D m → ℝ) :
    embed3D hm x ⟨0, by omega⟩ = EuclideanSpace.single 0 1 := by
  ext k; fin_cases k <;> simp [embed3D, EuclideanSpace.single]

/-- Second normalized vertex vector has third coordinate `0`. -/
theorem embed3D_one_two {m : ℕ} (hm : 2 ≤ m) (x : FreeIdx3D m → ℝ) :
    (embed3D hm x ⟨1, by omega⟩).ofLp 2 = 0 := by simp [embed3D]

/-- The 3D `(3V - 7)`-variable quadratic function `f` (`function-f`, `main.tex:694-697`). -/
noncomputable def reducedShadowFunc3D {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℤ) (x : FreeIdx3D m → ℝ) : ℝ :=
  weightedShadowForm parent (fun i ↦ (c i : ℝ)) (embed3D hm x)

/-- The Hessian matrix `Hf` (`main.tex:709-710`) of `reducedShadowFunc3D`. -/
noncomputable def shadowHessian3D {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℤ) :
    Matrix (FreeIdx3D m) (FreeIdx3D m) ℝ :=
  let M1 := (shadowQuadMatrix parent c).submatrix (shift1 hm) (shift1 hm)
  let M2 := (shadowQuadMatrix parent c).submatrix (shift2 hm) (shift2 hm)
  Matrix.fromBlocks ((2 : ℝ) • M1) 0 0 (Matrix.fromBlocks ((2 : ℝ) • M1) 0 0 ((2 : ℝ) • M2))

/-- Linear gradient term `g` of `reducedShadowFunc3D` at the origin. -/
noncomputable def shadowGrad3D {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℤ) : FreeIdx3D m → ℝ
  | Sum.inl k => 2 * shadowQuadMatrix parent c (shift1 hm k) ⟨0, by omega⟩
  | Sum.inr _ => 0

private lemma sum_shift1 {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℝ) :
    ∑ a : Fin m, f a = f ⟨0, by omega⟩ + ∑ k : Fin (m - 1), f (shift1 hm k) := by
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  exact congrArg (f ⟨0, by omega⟩ + ·)
    (Finset.sum_congr rfl fun _ _ ↦ congrArg f (Fin.ext (by simp [e, shift1])))

private lemma sum_shift2 {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℝ) :
    ∑ a : Fin m, f a = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ k : Fin (m - 2), f (shift2 hm k) := by
  let e : Fin ((m - 2) + 2) ≃ Fin m := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg f (Fin.ext (by simp [e])))
    (congrArg f (Fin.ext (by simp [e]))))
    (Finset.sum_congr rfl fun _ _ ↦ congrArg f (Fin.ext (by simp [e, shift2])))

private lemma hessian_quad {m : ℕ} (hm : 2 ≤ m) (parent : Fin (m + 1) → Fin (m + 1))
    (c : Fin (m + 1) → ℤ) (x : FreeIdx3D m → ℝ) :
    let M := shadowQuadMatrix parent c
    x ⬝ᵥ (shadowHessian3D hm parent c *ᵥ x) =
      2 * ((x ∘ Sum.inl) ⬝ᵥ (M.submatrix (shift1 hm) (shift1 hm) *ᵥ (x ∘ Sum.inl))) +
      2 * ((x ∘ Sum.inr ∘ Sum.inl) ⬝ᵥ
        (M.submatrix (shift1 hm) (shift1 hm) *ᵥ (x ∘ Sum.inr ∘ Sum.inl))) +
      2 * ((x ∘ Sum.inr ∘ Sum.inr) ⬝ᵥ
        (M.submatrix (shift2 hm) (shift2 hm) *ᵥ (x ∘ Sum.inr ∘ Sum.inr))) := by
  simp only [shadowHessian3D, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, Function.comp_apply,
    Finset.mul_sum]
  rw [← add_assoc]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma reducedShadowFunc3D_eq_sum_dot {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (x : FreeIdx3D m → ℝ) :
    let M := shadowQuadMatrix parent c
    reducedShadowFunc3D hm parent c x =
      (fun a ↦ (embed3D hm x a).ofLp 0) ⬝ᵥ (M *ᵥ fun a ↦ (embed3D hm x a).ofLp 0) +
      (fun a ↦ (embed3D hm x a).ofLp 1) ⬝ᵥ (M *ᵥ fun a ↦ (embed3D hm x a).ofLp 1) +
      (fun a ↦ (embed3D hm x a).ofLp 2) ⬝ᵥ (M *ᵥ fun a ↦ (embed3D hm x a).ofLp 2) := by
  unfold reducedShadowFunc3D; rw [weightedShadowForm_eq_quadForm parent hpar c (embed3D hm x)]
  have hin : ∀ a b, ⟪embed3D hm x a, embed3D hm x b⟫ =
      (embed3D hm x a).ofLp 0 * (embed3D hm x b).ofLp 0 +
      (embed3D hm x a).ofLp 1 * (embed3D hm x b).ofLp 1 +
      (embed3D hm x a).ofLp 2 * (embed3D hm x b).ofLp 2 := fun _ _ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hd : ∀ u : Fin m → ℝ, ∑ a, ∑ b, shadowQuadMatrix parent c a b * (u a * u b) =
      u ⬝ᵥ (shadowQuadMatrix parent c *ᵥ u) := fun _ ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hin, mul_add, Finset.sum_add_distrib]; rw [hd, hd, hd]

/-- Exact quadratic expansion `f(x) = (1 / 2) xᵀ Hf x + gᵀ x + M_{0,0}` of `reducedShadowFunc3D`. -/
theorem reducedShadowFunc3D_eq_quad {m : ℕ} (hm : 2 ≤ m) (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (x : FreeIdx3D m → ℝ) :
    reducedShadowFunc3D hm parent c x =
      ((1 : ℝ) / 2) * (x ⬝ᵥ (shadowHessian3D hm parent c *ᵥ x)) +
      shadowGrad3D hm parent c ⬝ᵥ x + shadowQuadMatrix parent c ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let M := shadowQuadMatrix parent c
  have hsym : ∀ a b, M a b = M b a := fun a b ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (shadowQuadMatrix_isSymm parent c) b) a
  have hu0 : (fun a ↦ (embed3D hm x a).ofLp 0) ⬝ᵥ (M *ᵥ fun a ↦ (embed3D hm x a).ofLp 0) =
      M ⟨0, by omega⟩ ⟨0, by omega⟩ + 2 * (∑ k, M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k)) +
      (x ∘ Sum.inl) ⬝ᵥ (M.submatrix (shift1 hm) (shift1 hm) *ᵥ (x ∘ Sum.inl)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply,
      sum_shift1 hm, show (embed3D hm x ⟨0, by omega⟩).ofLp 0 = 1 by simp [embed3D],
      show ∀ k, (embed3D hm x (shift1 hm k)).ofLp 0 = x (.inl k) from fun k ↦ by
        simp [embed3D, shift1], one_mul, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have h2 : ∑ k : Fin (m - 1), M ⟨0, by omega⟩ (shift1 hm k) * x (.inl k) =
        ∑ k, M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [hsym]
    have h2' : ∑ k : Fin (m - 1), x (.inl k) * M (shift1 hm k) ⟨0, by omega⟩ =
        ∑ k, M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsum2 : ∑ k : Fin (m - 1), 2 * (M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k)) =
        ∑ k, (M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k) +
          M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k)) := Finset.sum_congr rfl fun _ _ ↦ two_mul _
    have hq : ∑ i, ∑ j, x (.inl i) * (M (shift1 hm i) (shift1 hm j) * x (.inl j)) =
        ∑ i, ∑ j, x (.inl i) * M (shift1 hm i) (shift1 hm j) * x (.inl j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2, h2', hsum2, Finset.sum_add_distrib, hq]; ring
  have hu1 : (fun a ↦ (embed3D hm x a).ofLp 1) ⬝ᵥ (M *ᵥ fun a ↦ (embed3D hm x a).ofLp 1) =
      (x ∘ Sum.inr ∘ Sum.inl) ⬝ᵥ
        (M.submatrix (shift1 hm) (shift1 hm) *ᵥ (x ∘ Sum.inr ∘ Sum.inl)) := by
    simp [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, sum_shift1 hm,
      show (embed3D hm x ⟨0, by omega⟩).ofLp 1 = 0 by simp [embed3D],
      show ∀ k, (embed3D hm x (shift1 hm k)).ofLp 1 = x (.inr (.inl k)) from fun k ↦ by
        simp [embed3D, shift1]]
  have hu2 : (fun a ↦ (embed3D hm x a).ofLp 2) ⬝ᵥ (M *ᵥ fun a ↦ (embed3D hm x a).ofLp 2) =
      (x ∘ Sum.inr ∘ Sum.inr) ⬝ᵥ
        (M.submatrix (shift2 hm) (shift2 hm) *ᵥ (x ∘ Sum.inr ∘ Sum.inr)) := by
    simp [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, sum_shift2 hm,
      show (embed3D hm x ⟨0, by omega⟩).ofLp 2 = 0 by simp [embed3D],
      show (embed3D hm x ⟨1, by omega⟩).ofLp 2 = 0 by simp [embed3D],
      show ∀ k, (embed3D hm x (shift2 hm k)).ofLp 2 = x (.inr (.inr k)) from fun k ↦ by
        simp [embed3D, shift2]]
  have hg : shadowGrad3D hm parent c ⬝ᵥ x =
      2 * ∑ k, M (shift1 hm k) ⟨0, by omega⟩ * x (.inl k) := by
    simp only [shadowGrad3D, dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      add_zero, Finset.mul_sum, mul_assoc, M]
  rw [reducedShadowFunc3D_eq_sum_dot hm parent hpar c x, hu0, hu1, hu2, hessian_quad hm parent c x,
    hg]; ring

/-- **Exact 3D equivalence (`main.tex:692-725`)**: `shadowQuadMatrix` is positive definite iff the
`(3V - 7) × (3V - 7)` Hessian `shadowHessian3D` is positive definite and `reducedShadowFunc3D`
attains a strictly positive global minimum. -/
theorem posDef_shadowQuadMatrix_iff_hessian_posDef_and_min_pos {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ) :
    (shadowQuadMatrix parent c).PosDef ↔
      (shadowHessian3D hm parent c).PosDef ∧
        ∃ x₀ : FreeIdx3D m → ℝ, 0 < reducedShadowFunc3D hm parent c x₀ ∧
          ∀ x : FreeIdx3D m → ℝ,
            reducedShadowFunc3D hm parent c x₀ ≤ reducedShadowFunc3D hm parent c x := by
  refine ⟨fun hM ↦ ?_, fun ⟨hH, x₀, hx₀, hmin⟩ ↦ ?_⟩
  · have hMe : ∀ a b, shadowQuadMatrix parent c a b = shadowQuadMatrix parent c b a := fun a b ↦ by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (shadowQuadMatrix_isSymm parent c) b) a
    have hB1 := hM.submatrix (e := shift1 hm) fun _ _ h ↦
      Fin.ext (by simpa [shift1] using congrArg Fin.val h)
    have hB2 := hM.submatrix (e := shift2 hm) fun _ _ h ↦
      Fin.ext (by simpa [shift2] using congrArg Fin.val h)
    have hH : (shadowHessian3D hm parent c).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i | i) (j | j | j) <;> simp [shadowHessian3D, Matrix.fromBlocks, hMe]))
        fun x hx ↦ ?_
      simp only [star_trivial]; rw [hessian_quad hm parent c x]
      have hn1 := hB1.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
      have hn2 := hB1.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr ∘ Sum.inl)
      have hn3 := hB2.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr ∘ Sum.inr)
      simp only [star_trivial] at hn1 hn2 hn3
      by_cases h1 : x ∘ Sum.inl ≠ 0
      · have hp := hB1.dotProduct_mulVec_pos h1; simp only [star_trivial] at hp; linarith
      · by_cases h2 : x ∘ Sum.inr ∘ Sum.inl ≠ 0
        · have hp := hB1.dotProduct_mulVec_pos h2; simp only [star_trivial] at hp; linarith
        · have hp := hB2.dotProduct_mulVec_pos (x := x ∘ Sum.inr ∘ Sum.inr) fun h3 ↦
            hx <| funext fun idx ↦ by
              rcases idx with a | a | a
              · exact congrFun (not_not.mp h1) a
              · exact congrFun (not_not.mp h2) a
              · exact congrFun h3 a
          simp only [star_trivial] at hp; linarith
    let : Invertible (shadowHessian3D hm parent c) := hH.isUnit.invertible
    obtain ⟨x₀, hHx₀⟩ : ∃ x₀, shadowHessian3D hm parent c *ᵥ x₀ = -shadowGrad3D hm parent c :=
      ⟨-((shadowHessian3D hm parent c)⁻¹ *ᵥ shadowGrad3D hm parent c),
        by simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec]⟩
    refine ⟨hH, x₀, ?_, fun x ↦ ?_⟩
    · refine weightedShadowForm_pos_of_posDef parent hpar c hM fun hz ↦ ?_
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) (congrFun hz ⟨0, by omega⟩)
      rw [embed3D_zero] at h0; simp [EuclideanSpace.single] at h0
    · rw [reducedShadowFunc3D_eq_quad hm parent hpar c x,
        reducedShadowFunc3D_eq_quad hm parent hpar c x₀]
      have hnn : 0 ≤ (x - x₀) ⬝ᵥ (shadowHessian3D hm parent c *ᵥ (x - x₀)) := by
        simpa using hH.posSemidef.dotProduct_mulVec_nonneg (x - x₀)
      have hcomm : x ⬝ᵥ (shadowHessian3D hm parent c *ᵥ x₀) =
          x₀ ⬝ᵥ (shadowHessian3D hm parent c *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.isHermitian_iff_isSymm.mp hH.1, dotProduct_comm]
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm] at hnn
      rw [show shadowGrad3D hm parent c = -(shadowHessian3D hm parent c *ᵥ x₀) by
          rw [hHx₀, neg_neg], neg_dotProduct, neg_dotProduct,
        dotProduct_comm (shadowHessian3D hm parent c *ᵥ x₀) x, hcomm,
        dotProduct_comm (shadowHessian3D hm parent c *ᵥ x₀) x₀]
      linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (shadowQuadMatrix_isSymm parent c)) fun u hu ↦ ?_
    simp only [star_trivial]; set M := shadowQuadMatrix parent c
    by_cases hu0 : u ⟨0, by omega⟩ = 0
    · let y : Fin (m - 1) → ℝ := u ∘ shift1 hm
      have hy : y ≠ 0 := fun h ↦ hu <| funext fun a ↦ by
        by_cases ha : a.val = 0
        · exact (Fin.ext ha : a = ⟨0, by omega⟩) ▸ hu0
        · rw [show a = shift1 hm ⟨a.val - 1, by omega⟩ from Fin.ext (by simp [shift1]; omega)]
          exact congrFun h ⟨a.val - 1, by omega⟩
      let x : FreeIdx3D m → ℝ := Sum.elim y (fun _ ↦ 0)
      have hp := hH.dotProduct_mulVec_pos (x := x) fun h ↦ hy (funext fun k ↦ congrFun h (.inl k))
      simp only [star_trivial] at hp; rw [hessian_quad hm parent c x] at hp
      have hx1 : x ∘ Sum.inl = y := rfl
      have hz1 : x ∘ Sum.inr ∘ Sum.inl = 0 := rfl
      have hz2 : x ∘ Sum.inr ∘ Sum.inr = 0 := rfl
      simp only [hx1, hz1, hz2, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero] at hp
      have heq : u ⬝ᵥ (M *ᵥ u) = y ⬝ᵥ (M.submatrix (shift1 hm) (shift1 hm) *ᵥ y) := by
        simp [dotProduct, Matrix.mulVec, sum_shift1 hm, hu0, y]
      linarith
    · set s := u ⟨0, by omega⟩
      let x : FreeIdx3D m → ℝ := Sum.elim (fun k ↦ u (shift1 hm k) / s) (fun _ ↦ 0)
      have hu0_eq : (fun a ↦ (embed3D hm x a).ofLp 0) = s⁻¹ • u := by
        ext a; by_cases ha : a.val = 0
        · rw [show a = ⟨0, by omega⟩ from Fin.ext ha]
          simp only [Pi.smul_apply, smul_eq_mul, embed3D, ↓reduceDIte, Matrix.cons_val_zero]
          exact (inv_mul_cancel₀ hu0).symm
        · rw [show a = shift1 hm ⟨a.val - 1, by omega⟩ from Fin.ext (by simp [shift1]; omega)]
          simp [embed3D, shift1, x, div_eq_inv_mul]
      have hu1_eq : (fun a ↦ (embed3D hm x a).ofLp 1) = 0 := by
        ext a; simp only [embed3D, Pi.zero_apply]; split_ifs <;> rfl
      have hu2_eq : (fun a ↦ (embed3D hm x a).ofLp 2) = 0 := by
        ext a; simp only [embed3D, Pi.zero_apply]; split_ifs <;> rfl
      have hpos_fx : 0 < reducedShadowFunc3D hm parent c x := lt_of_lt_of_le hx₀ (hmin x)
      rw [reducedShadowFunc3D_eq_sum_dot hm parent hpar c x, hu0_eq, hu1_eq, hu2_eq,
        Matrix.mulVec_zero, dotProduct_zero, add_zero, add_zero, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hpos_fx
      exact pos_of_mul_pos_right hpos_fx (mul_self_nonneg (s⁻¹))

/-- Forward implication from `posDef_shadowQuadMatrix_iff_hessian_posDef_and_min_pos`. -/
theorem hessian_posDef_and_min_pos_of_posDef {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (hM : (shadowQuadMatrix parent c).PosDef) :
    (shadowHessian3D hm parent c).PosDef ∧
      ∃ x₀ : FreeIdx3D m → ℝ, 0 < reducedShadowFunc3D hm parent c x₀ ∧
        ∀ x : FreeIdx3D m → ℝ,
          reducedShadowFunc3D hm parent c x₀ ≤ reducedShadowFunc3D hm parent c x :=
  (posDef_shadowQuadMatrix_iff_hessian_posDef_and_min_pos hm parent hpar c).mp hM

/-- Uniform strictly positive lower bound on `reducedShadowFunc3D` from `PosDef`. -/
theorem reducedShadowFunc3D_pos_lower_bound {m : ℕ} (hm : 2 ≤ m)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (hM : (shadowQuadMatrix parent c).PosDef) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x : FreeIdx3D m → ℝ, m₀ ≤ reducedShadowFunc3D hm parent c x :=
  let ⟨_, x₀, hx₀, hmin⟩ := hessian_posDef_and_min_pos_of_posDef hm parent hpar c hM
  ⟨reducedShadowFunc3D hm parent c x₀, hx₀, hmin⟩

/-! ### 3. Exact integer Schur-complement positive-definiteness verifier -/

/-- Safe entry lookup for an integer matrix stored as `List (List ℤ)`. -/
def matAt (A : List (List ℤ)) (p q : ℕ) : ℤ := (A.getD p []).getD q 0

/-- Greatest common divisor of the absolute values in a row of integers. -/
def listGcd : List ℤ → ℕ | [] => 0 | x :: xs => Nat.gcd x.natAbs (listGcd xs)

/-- Greatest common divisor of all entries in an integer matrix `List (List ℤ)`. -/
def matGcd : List (List ℤ) → ℕ | [] => 0 | row :: rows => Nat.gcd (listGcd row) (matGcd rows)

private lemma listGcd_dvd_getD : ∀ (l : List ℤ) (q : ℕ), (listGcd l : ℤ) ∣ l.getD q 0
  | [], _ => by simp [listGcd]
  | x :: xs, 0 => by simpa [listGcd] using Int.natCast_dvd.mpr (Nat.gcd_dvd_left x.natAbs _)
  | _ :: xs, q + 1 => dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (listGcd_dvd_getD xs q)

private lemma matGcd_dvd_matAt : ∀ (A : List (List ℤ)) (p q : ℕ), (matGcd A : ℤ) ∣ matAt A p q
  | [], _, _ => by simp [matAt, matGcd]
  | r :: _, 0, q => dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) (listGcd_dvd_getD r q)
  | _ :: rs, p + 1, q =>
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) (matGcd_dvd_matAt rs p q)

/-- Unnormalized integer Schur complement of the `(0, 0)` pivot. -/
def schurRaw (n : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  let a := matAt A 0 0
  (List.range n).map fun p ↦ (List.range n).map fun q ↦
    a * matAt A (p + 1) (q + 1) - matAt A 0 (p + 1) * matAt A 0 (q + 1)

/-- One gcd-normalized integer Schur-complement elimination step reducing size `n + 1` to `n`. -/
def schurStep (n : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  let S := schurRaw n A; let g : ℤ := ((max 1 (matGcd S) : ℕ) : ℤ)
  S.map fun row ↦ row.map fun x ↦ x / g

/-- Computable exact integer Schur-complement positive-definiteness checker. -/
def checkSchurPD : ℕ → List (List ℤ) → Bool
  | 0, _ => true | n + 1, A => decide (0 < matAt A 0 0) && checkSchurPD n (schurStep n A)

private lemma matAt_schurStep_mul {n p q : ℕ} (A : List (List ℤ)) (hp : p < n) (hq : q < n) :
    ((max 1 (matGcd (schurRaw n A)) : ℕ) : ℤ) * matAt (schurStep n A) p q =
      matAt A 0 0 * matAt A (p + 1) (q + 1) - matAt A 0 (p + 1) * matAt A 0 (q + 1) := by
  set S := schurRaw n A
  have hdvd : ((max 1 (matGcd S) : ℕ) : ℤ) ∣ matAt S p q := by
    by_cases h : matGcd S = 0
    · simp [h]
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero h)]; exact matGcd_dvd_matAt S p q
  have hp' : p < S.length := by simp [S, schurRaw, hp]
  have hq' : q < S[p].length := by simp [S, schurRaw, hq]
  have hstep : matAt (schurStep n A) p q = matAt S p q / ((max 1 (matGcd S) : ℕ) : ℤ) := by
    simp [matAt, schurStep, S, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hp', List.getElem?_eq_getElem hq']
  rw [hstep, Int.mul_ediv_cancel' hdvd]; simp [matAt, S, schurRaw, hp, hq]

/-- Soundness of `checkSchurPD` in every real inner product space `E`. -/
theorem quadForm_pos_of_checkSchurPD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ {n : ℕ} {A : List (List ℤ)},
      (∀ p q : Fin n, matAt A p.val q.val = matAt A q.val p.val) → checkSchurPD n A = true →
      (∀ v : Fin n → E, 0 ≤ ∑ p : Fin n, ∑ q : Fin n, (matAt A p.val q.val : ℝ) * ⟪v p, v q⟫) ∧
      (∀ v : Fin n → E, v ≠ 0 →
        0 < ∑ p : Fin n, ∑ q : Fin n, (matAt A p.val q.val : ℝ) * ⟪v p, v q⟫)
  | 0, _, _, _ => ⟨fun _ ↦ by simp, fun v hv ↦ absurd (funext fun i ↦ Fin.elim0 i) hv⟩
  | n + 1, A, hsym, hchk => by
      simp only [checkSchurPD, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have ha_pos : (0 : ℝ) < (matAt A 0 0 : ℝ) := by exact_mod_cast hchk.1
      set g : ℕ := max 1 (matGcd (schurRaw n A))
      have hg_nat : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_nat
      have hsub_sym : ∀ p q : Fin n,
          matAt (schurStep n A) p.val q.val = matAt (schurStep n A) q.val p.val := fun p q ↦ by
        have hs := hsym p.succ q.succ; simp only [Fin.val_succ] at hs
        exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hg_nat.ne')
          (by rw [matAt_schurStep_mul A p.isLt q.isLt, matAt_schurStep_mul A q.isLt p.isLt, hs]
              ring)
      obtain ⟨ih_nn, ih_pos⟩ := quadForm_pos_of_checkSchurPD (E := E) hsub_sym hchk.2
      have hschur (v : Fin (n + 1) → E) :
          (matAt A 0 0 : ℝ) * (∑ p, ∑ q, (matAt A p.val q.val : ℝ) * ⟪v p, v q⟫) =
            ‖(matAt A 0 0 : ℝ) • v 0 + ∑ p : Fin n, (matAt A 0 (p.val + 1) : ℝ) • v p.succ‖ ^ 2 +
            (g : ℝ) * (∑ p : Fin n, ∑ q : Fin n,
              (matAt (schurStep n A) p.val q.val : ℝ) * ⟪v p.succ, v q.succ⟫) := by
        let a : ℝ := matAt A 0 0; let b : Fin n → ℝ := fun p ↦ matAt A 0 (p.val + 1)
        let w : Fin n → E := fun p ↦ v p.succ
        have hu_sq : ‖a • v 0 + ∑ p, b p • w p‖ ^ 2 = a ^ 2 * ⟪v 0, v 0⟫ +
            2 * a * (∑ p, b p * ⟪v 0, w p⟫) + ∑ p, ∑ q, b p * b q * ⟪w p, w q⟫ := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm (∑ p, b p • w p) (a • v 0)]
          simp only [inner_smul_left, inner_smul_right, sum_inner, inner_sum, RCLike.conj_to_real]
          have h0 : ∑ p, b p * ⟪w p, v 0⟫ = ∑ p, b p * ⟪v 0, w p⟫ :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
          have h1 : ∑ p, b p * ∑ q, b q * ⟪w q, w p⟫ = ∑ p, ∑ q, b p * b q * ⟪w p, w q⟫ :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [real_inner_comm]; ring
          rw [h0, h1]; ring
        have hlhs : ∑ p, ∑ q, (matAt A p.val q.val : ℝ) * ⟪v p, v q⟫ =
            a * ⟪v 0, v 0⟫ + 2 * (∑ p, b p * ⟪v 0, w p⟫) +
            ∑ p, ∑ q, (matAt A (p.val + 1) (q.val + 1) : ℝ) * ⟪w p, w q⟫ := by
          rw [Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
          have hs' : ∑ p : Fin n, (matAt A (p.val + 1) 0 : ℝ) * ⟪w p, v 0⟫ =
              ∑ p : Fin n, b p * ⟪v 0, w p⟫ := Finset.sum_congr rfl fun p _ ↦ by
            have hs := hsym p.succ 0; simp only [Fin.val_succ, Fin.val_zero] at hs
            rw [hs, real_inner_comm]
          rw [Finset.sum_add_distrib, hs']; ring
        have hdiff : (g : ℝ) * (∑ p, ∑ q, (matAt (schurStep n A) p.val q.val : ℝ) * ⟪w p, w q⟫) =
            a * (∑ p, ∑ q, (matAt A (p.val + 1) (q.val + 1) : ℝ) * ⟪w p, w q⟫) -
            ∑ p, ∑ q, b p * b q * ⟪w p, w q⟫ := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          have hc : ((g : ℤ) * matAt (schurStep n A) p.val q.val : ℝ) =
              ((matAt A 0 0 * matAt A (p.val + 1) (q.val + 1) -
                matAt A 0 (p.val + 1) * matAt A 0 (q.val + 1) : ℤ) : ℝ) := by
            exact_mod_cast matAt_schurStep_mul A p.isLt q.isLt
          simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub] at hc
          change (g : ℝ) * ((matAt (schurStep n A) p.val q.val : ℝ) * ⟪w p, w q⟫) = _
          rw [← mul_assoc, hc]; ring
        change a * _ = ‖a • v 0 + ∑ p, b p • w p‖ ^ 2 +
          (g : ℝ) * ∑ p, ∑ q, (matAt (schurStep n A) p.val q.val : ℝ) * ⟪w p, w q⟫
        rw [hlhs, hu_sq, hdiff]; ring
      refine ⟨fun v ↦ nonneg_of_mul_nonneg_right
          (hschur v ▸ add_nonneg (sq_nonneg _) (mul_nonneg hg_pos.le (ih_nn _))) ha_pos,
        fun v hv ↦ pos_of_mul_pos_right ?_ ha_pos.le⟩
      rw [hschur v]
      by_cases hw : (fun p : Fin n ↦ v p.succ) = 0
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv <| funext (Fin.cases h0 fun p ↦ congrFun hw p)
        simp only [show ∀ p : Fin n, v p.succ = 0 from fun p ↦ congrFun hw p,
          smul_zero, Finset.sum_const_zero, add_zero]
        exact add_pos_of_pos_of_nonneg
          (sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ha_pos.ne' hv0)))
          (mul_nonneg hg_pos.le (ih_nn _))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hg_pos (ih_pos _ hw))

/-- Matrix `PosDef` criterion for integer matrices passing `checkSchurPD`. -/
theorem matrix_posDef_of_checkSchurPD {n : ℕ} {A : List (List ℤ)}
    (hsym : ∀ p q : Fin n, matAt A p.val q.val = matAt A q.val p.val)
    (hchk : checkSchurPD n A = true) :
    (Matrix.of fun p q : Fin n ↦ (matAt A p.val q.val : ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext p q; simp [hsym q p])) fun x hx ↦ ?_
  convert (quadForm_pos_of_checkSchurPD (E := ℝ) hsym hchk).2 x hx using 1
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Computable `m × m` integer matrix `2 * M_{parent, c}` as `List (List ℤ)`. -/
def twoShadowQuadList (m : ℕ) (parentList : List ℕ) (cList : List ℤ) : List (List ℤ) :=
  (List.range m).map fun a ↦ (List.range m).map fun b ↦
    (if 0 < a ∧ a = b then 2 * cList.getD a 0 else 0)
    - (if 0 < a ∧ parentList.getD a 0 = b then cList.getD a 0 else 0)
    - (if 0 < b ∧ parentList.getD b 0 = a then cList.getD b 0 else 0)
    + cList.getD m 0 * (2 + (if parentList.getD m 0 = a then 1 else 0)
                          + (if parentList.getD m 0 = b then 1 else 0))

/-- Entry agreement between `twoShadowQuadList` and `twoShadowQuadMatrix`. -/
theorem matAt_twoShadowQuadList {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℤ)
    (parentList : List ℕ) (cList : List ℤ)
    (hp : ∀ i : Fin (m + 1), parentList.getD i.val 0 = (parent i).val)
    (hc : ∀ i : Fin (m + 1), cList.getD i.val 0 = c i) (a b : Fin m) :
    matAt (twoShadowQuadList m parentList cList) a.val b.val =
      twoShadowQuadMatrix parent c a b := by
  simp only [matAt, twoShadowQuadList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range a.isLt, List.getElem?_range b.isLt, Option.map_some, Option.getD_some,
    twoShadowQuadMatrix, Matrix.of_apply]
  have hpa := hp a.castSucc; have hpb := hp b.castSucc; have hpm := hp (Fin.last m)
  have hca := hc a.castSucc; have hcb := hc b.castSucc; have hcm := hc (Fin.last m)
  simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD] at hpa hpb hpm hca hcb hcm
  rw [hpa, hpb, hpm, hca, hcb, hcm]; simp only [Fin.ext_iff]

/-- Positive definiteness of `shadowQuadMatrix` from `checkSchurPD` on `twoShadowQuadList`. -/
theorem posDef_shadowQuadMatrix_of_checkSchurPD {m : ℕ}
    (parent : Fin (m + 1) → Fin (m + 1)) (c : Fin (m + 1) → ℤ) (parentList : List ℕ)
    (cList : List ℤ) (hp : ∀ i : Fin (m + 1), parentList.getD i.val 0 = (parent i).val)
    (hc : ∀ i : Fin (m + 1), cList.getD i.val 0 = c i)
    (hchk : checkSchurPD m (twoShadowQuadList m parentList cList) = true) :
    (shadowQuadMatrix parent c).PosDef := by
  have hsym : ∀ a b : Fin m, matAt (twoShadowQuadList m parentList cList) a.val b.val =
      matAt (twoShadowQuadList m parentList cList) b.val a.val := fun a b ↦ by
    rw [matAt_twoShadowQuadList parent c parentList cList hp hc a b,
        matAt_twoShadowQuadList parent c parentList cList hp hc b a]
    simpa [Matrix.transpose_apply] using congrFun (congrFun (twoShadowQuadMatrix_symm parent c) b) a
  have hpd := matrix_posDef_of_checkSchurPD hsym hchk
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (shadowQuadMatrix_isSymm parent c)) fun x hx ↦ ?_
  let B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a b ↦ (matAt (twoShadowQuadList m parentList cList) a.val b.val : ℝ)
  have heq : shadowQuadMatrix parent c = ((1 : ℝ) / 2) • B := by
    ext a b; simp [B, shadowQuadMatrix, matAt_twoShadowQuadList parent c parentList cList hp hc a b]
  rw [heq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by norm_num) (hpd.dotProduct_mulVec_pos hx)

/-- Unsolvability of a shadowing system in any real inner product space from a passing
`checkSchurPD` integer weight certificate. -/
theorem no_balanced_solution_of_checkSchurPD
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (hm : 0 < m)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (c : Fin (m + 1) → ℤ)
    (hcpos : ∀ i : Fin (m + 1), 0 < i.val → 0 < c i) (parentList : List ℕ) (cList : List ℤ)
    (hp : ∀ i : Fin (m + 1), parentList.getD i.val 0 = (parent i).val)
    (hc : ∀ i : Fin (m + 1), cList.getD i.val 0 = c i)
    (hchk : checkSchurPD m (twoShadowQuadList m parentList cList) = true) :
    ¬ ∃ v : Fin (m + 1) → E, v ⟨0, Nat.lt_succ_of_lt hm⟩ ≠ 0 ∧ (∑ i : Fin (m + 1), v i = 0) ∧
        ∀ i : Fin (m + 1), 0 < i.val → WeakVertexShadows (v i) (v (parent i)) :=
  no_balanced_solution_of_pos_weightedShadowForm hm parent (fun i ↦ (c i : ℝ))
    (fun i hi ↦ by exact_mod_cast hcpos i hi) fun _ hr0 ↦
      weightedShadowForm_pos_of_posDef parent hpar c
        (posDef_shadowQuadMatrix_of_checkSchurPD parent c parentList cList hp hc hchk)
        (fun hz ↦ hr0 (congrFun hz ⟨0, hm⟩))

/-! ### 4. Rooted-tree canonicalization (`RTree`, `allSortedRTrees`) -/

/-- Unlabeled rooted tree whose children are stored in a list. -/
inductive RTree : Type | node (children : List RTree) : RTree deriving Repr

private theorem RTree.ind {P : RTree → Prop}
    (hnode : ∀ cs : List RTree, (∀ c ∈ cs, P c) → P (.node cs)) (t : RTree) : P t :=
  @RTree.rec P (fun cs ↦ ∀ c ∈ cs, P c) hnode (fun _ h ↦ by cases h)
    (fun _ _ hhd htl _ hc ↦ by cases hc with | head => exact hhd | tail _ h => exact htl _ h) t

/-- Structural boolean equality on `RTree`. -/
def RTree.beq : RTree → RTree → Bool | .node cs, .node ds => beqList cs ds where
  /-- Structural boolean equality on lists of rooted trees. -/
  beqList : List RTree → List RTree → Bool
    | [], [] => true | a :: as, b :: bs => a.beq b && beqList as bs | _, _ => false

/-- Equivalence between structural boolean equality `RTree.beq` and propositional equality. -/
theorem RTree.beq_eq_true (a : RTree) : ∀ b : RTree, a.beq b = true ↔ a = b :=
  RTree.ind (P := fun x ↦ ∀ b : RTree, x.beq b = true ↔ x = b) (fun cs ih ⟨ds⟩ ↦ by
    rw [RTree.beq, RTree.node.injEq]; induction cs generalizing ds with
    | nil => cases ds <;> simp [RTree.beq.beqList]
    | cons c _ ihr => cases ds with
      | nil => simp [RTree.beq.beqList]
      | cons d ds =>
          simp [RTree.beq.beqList, ih c (by simp), ihr (fun x hx ↦ ih x (by simp [hx]))]) a

instance : DecidableEq RTree := fun a b ↦ decidable_of_iff (a.beq b = true) (RTree.beq_eq_true a b)

/-- Number of vertices of a rooted tree. -/
def RTree.size : RTree → ℕ | .node cs => 1 + sizeList cs where
  /-- Total vertex count of a list of rooted trees. -/
  sizeList : List RTree → ℕ | [] => 0 | t :: ts => t.size + sizeList ts

@[simp] theorem RTree.size_node (cs : List RTree) :
    (RTree.node cs).size = 1 + (cs.map RTree.size).sum := by
  have h : ∀ l, RTree.size.sizeList l = (l.map RTree.size).sum := fun l ↦ by
    induction l with | nil => rfl | cons c cs ih => simp [RTree.size.sizeList, ih]
  rw [RTree.size, h]

/-- Every rooted tree has strictly positive vertex count. -/
theorem RTree.size_pos (t : RTree) : 0 < t.size := by cases t; simp

/-- Preorder degree code of a rooted tree. -/
def RTree.toCode : RTree → List ℕ | .node cs => cs.length :: codeList cs where
  /-- Concatenated preorder degree codes of a list of rooted trees. -/
  codeList : List RTree → List ℕ | [] => [] | t :: ts => t.toCode ++ codeList ts

/-- Total preorder on `RTree` comparing `(t.size, t.toCode)` lexicographically. -/
def RTree.le (a b : RTree) : Bool := (compare (a.size :: a.toCode) (b.size :: b.toCode)).isLE

/-- Predicate checking that a list of rooted trees is nondecreasing under `RTree.le`. -/
def isChainLe : List RTree → Bool
  | [] | [_] => true | a :: b :: rest => a.le b && isChainLe (b :: rest)

private lemma mergeSort_isChainLe {α : Type*} (C : List α) (f : α → RTree) :
    isChainLe ((C.mergeSort fun a b ↦ (f a).le (f b)).map f) = true := by
  have hch : ∀ {l : List RTree}, l.Pairwise (fun a b ↦ a.le b = true) → isChainLe l = true := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih => cases l with
      | nil => intro _; rfl
      | cons b rest => intro h; rw [List.pairwise_cons] at h
                       simp [isChainLe, h.1 b (by simp), ih h.2]
  refine hch (List.pairwise_map.mpr (List.pairwise_mergeSort
    (le := fun a b ↦ (f a).le (f b)) (fun _ _ _ h1 h2 ↦ Std.TransOrd.isLE_trans h1 h2)
    (fun a b ↦ (Bool.or_eq_true _ _).mpr (by
      dsimp only [RTree.le]; rw [Std.OrientedOrd.eq_swap (a := (f a).size :: (f a).toCode)]
      cases compare ((f b).size :: (f b).toCode) ((f a).size :: (f a).toCode) <;> decide)) C))

/-- Canonicality predicate: children at every node are sorted in nondecreasing `RTree.le` order. -/
def RTree.isSorted : RTree → Bool | .node cs => isChainLe cs && allSorted cs where
  /-- Checks `isSorted` on every tree in a list. -/
  allSorted : List RTree → Bool | [] => true | t :: ts => t.isSorted && allSorted ts

@[simp] theorem RTree.isSorted_node (cs : List RTree) :
    (RTree.node cs).isSorted = (isChainLe cs && cs.all RTree.isSorted) := by
  have h : ∀ l, RTree.isSorted.allSorted l = l.all RTree.isSorted := fun l ↦ by
    induction l with | nil => rfl | cons c cs ih => simp [RTree.isSorted.allSorted, ih]
  rw [RTree.isSorted, h]

/-- Structurally recursive generator of all sorted forests of total size `rem` using `table`. -/
def allSortedForests (table : List (List RTree)) : ℕ → ℕ → Option RTree → List (List RTree)
  | _, 0, _ => [[]] | 0, _ + 1, _ => []
  | fuel + 1, rem + 1, minT => (List.range (rem + 1)).flatMap fun idx ↦
      let cands := (table.getD (idx + 1) []).filter fun t ↦
        match minT with | none => true | some m => m.le t
      cands.flatMap fun t ↦ (allSortedForests table fuel (rem - idx) (some t)).map (t :: ·)

/-- Dynamic-programming table of all canonical rooted trees of sizes `0, 1, ..., n`. -/
def sortedRTreesTable : ℕ → List (List RTree)
  | 0 => [[]]
  | n + 1 => let prev := sortedRTreesTable n; prev ++ [(allSortedForests prev n n none).map .node]

/-- Exhaustive list of all canonical (`isSorted`) rooted trees with exact vertex count `n`. -/
def allSortedRTrees (n : ℕ) : List RTree := (sortedRTreesTable n).getD n []

/-- Verification of rooted-tree counts (OEIS A000081) for `V = 1, ..., 7`. -/
theorem allSortedRTrees_length_le_seven :
    ((List.range 7).map fun k ↦ (allSortedRTrees (k + 1)).length) = [1, 1, 2, 4, 9, 20, 48] := by
  decide

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

private lemma length_sortedRTreesTable : ∀ n, (sortedRTreesTable n).length = n + 1
  | 0 => rfl | n + 1 => by simp [sortedRTreesTable, length_sortedRTreesTable n]

private lemma mem_allSortedForests {table : List (List RTree)} :
    ∀ (cs : List RTree) (fuel rem : ℕ) (minT : Option RTree), rem ≤ fuel →
      (∀ s ≤ rem, ∀ t : RTree, t.isSorted = true → t.size = s → t ∈ table.getD s []) →
      isChainLe cs = true → cs.all RTree.isSorted = true → (cs.map RTree.size).sum = rem →
      (∀ m, minT = some m → ∀ t rest, cs = t :: rest → m.le t = true) →
      cs ∈ allSortedForests table fuel rem minT
  | [], _, _, _, _, _, _, _, hsum, _ => by
      simp only [List.map_nil, List.sum_nil] at hsum; subst hsum; simp [allSortedForests]
  | t :: rest, fuel, rem, minT, hfuel, htab, hchain, hall, hsum, hmin => by
      have := t.size_pos; simp only [List.map_cons, List.sum_cons] at hsum
      obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      simp only [allSortedForests, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map]
      simp only [List.all_cons, Bool.and_eq_true] at hall
      refine ⟨t.size - 1, by omega, t, ⟨?_, ?_⟩, rest, ?_, rfl⟩
      · rw [show t.size - 1 + 1 = t.size by omega]; exact htab t.size (by omega) t hall.1 rfl
      · cases minT with | none => rfl | some m => exact hmin m rfl t rest rfl
      · have hrc : isChainLe rest = true := by
          cases rest with | nil => rfl | cons _ _ => exact (Bool.and_eq_true .. |>.mp hchain).2
        refine mem_allSortedForests rest fuel' (rem' - (t.size - 1)) (some t) (by omega)
          (fun s hs ↦ htab s (by omega)) hrc hall.2 (by omega) ?_
        rintro m hm u rs rfl; cases hm; exact (Bool.and_eq_true .. |>.mp hchain).1

/-- Every canonical (`isSorted`) rooted tree of size `n` belongs to `allSortedRTrees n`. -/
theorem mem_allSortedRTrees_of_isSorted :
    ∀ {n : ℕ} (t : RTree), t.isSorted = true → t.size = n → t ∈ allSortedRTrees n := by
  have htab : ∀ {k n : ℕ}, k ≤ n → (sortedRTreesTable n).getD k [] = allSortedRTrees k := by
    intro k n; induction n with
    | zero => intro hk; cases Nat.eq_zero_of_le_zero hk; rfl
    | succ n ih =>
        intro hk; by_cases hkn : k ≤ n
        · rw [sortedRTreesTable, getD_append_left _ _ _ (by rw [length_sortedRTreesTable]; omega),
            ih hkn]
        · obtain rfl : k = n + 1 := by omega
          rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
      rintro ⟨cs⟩ hsort hsize; simp only [RTree.size_node] at hsize
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [RTree.isSorted_node, Bool.and_eq_true] at hsort
      have hlast : allSortedRTrees (k + 1) =
          (allSortedForests (sortedRTreesTable k) k k none).map RTree.node := by
        unfold allSortedRTrees
        rw [sortedRTreesTable, getD_append_right _ _ _ (by rw [length_sortedRTreesTable])]
        simp [length_sortedRTreesTable]
      rw [hlast]; exact List.mem_map.mpr ⟨cs, mem_allSortedForests cs k k none le_rfl
        (fun s hs u hu hus ↦ by rw [htab hs]; exact ih s (by omega) u hu hus)
        hsort.1 hsort.2 (by omega) (fun _ h ↦ by cases h), rfl⟩

/-- Preorder parent-list auxiliary builder placing root at `base` with parent `p`. -/
def RTree.toParentListAux (p : ℕ) : RTree → ℕ → List ℕ
  | .node cs, base => p :: toParentListChildren base (base + 1) cs
where
  /-- Concatenates preorder parent lists for sibling subtrees with common parent `p`. -/
  toParentListChildren (p : ℕ) (nextIdx : ℕ) : List RTree → List ℕ
    | [] => []
    | c :: cs => c.toParentListAux p nextIdx ++ toParentListChildren p (nextIdx + c.size) cs

/-- Preorder parent list of `t`: length `t.size`, `0` at index `0`, and entry `< i` for `i > 0`. -/
def RTree.toParentList (t : RTree) : List ℕ := t.toParentListAux 0 0

private lemma children_parent_rel {α : Type*} {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1))
    (u : Fin (m + 1)) (base : ℕ) (fT : α → RTree) (fL : α → List (Fin (m + 1))) :
    ∀ (l : List α) (nextIdx : ℕ), base < nextIdx →
      (∀ x ∈ l, ∀ p b, ((fT x).toParentListAux p b).length = (fT x).size ∧
        ((fT x).toParentListAux p b).getD 0 0 = p ∧ ∀ k, 0 < k → k < (fT x).size →
          b ≤ ((fT x).toParentListAux p b).getD k 0 ∧
          ((fT x).toParentListAux p b).getD k 0 < b + k) →
      (∀ x ∈ l, (fT x).size = (fL x).length ∧ parent ((fL x).getD 0 0) = u ∧
        ∀ p b k, 0 < k → k < (fT x).size →
          parent ((fL x).getD k 0) = (fL x).getD (((fT x).toParentListAux p b).getD k 0 - b) 0) →
      let P := RTree.toParentListAux.toParentListChildren base nextIdx (l.map fT)
      let V := (l.map fL).flatten
      P.length = (l.map (RTree.size ∘ fT)).sum ∧ V.length = (l.map (RTree.size ∘ fT)).sum ∧
      ∀ j, j < (l.map (RTree.size ∘ fT)).sum →
        (P.getD j 0 = base ∨ nextIdx ≤ P.getD j 0) ∧ P.getD j 0 < nextIdx + j ∧
        parent (V.getD j 0) = if P.getD j 0 = base then u else V.getD (P.getD j 0 - nextIdx) 0
  | [], _, _, _, _ => ⟨rfl, rfl, fun _ hj ↦ by simp at hj⟩
  | c :: rest, nextIdx, hlt, haux, hps => by
      have hcb := haux c (by simp) base nextIdx; have hc := hps c (by simp)
      have hr := children_parent_rel parent u base fT fL rest (nextIdx + (fT c).size) (by omega)
        (fun x hx ↦ haux x (by simp [hx])) (fun x hx ↦ hps x (by simp [hx]))
      dsimp only at hr ⊢
      simp only [List.map_cons, Function.comp_apply, List.flatten_cons,
        RTree.toParentListAux.toParentListChildren, List.sum_cons, List.length_append]
      refine ⟨by rw [hcb.1, hr.1], by rw [← hc.1, hr.2.1], fun j hj ↦ ?_⟩
      by_cases hjc : j < (fT c).size
      · rw [getD_append_left _ _ _ (by omega), getD_append_left _ _ _ (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; rw [hcb.2.1]; exact ⟨.inl rfl, hlt, by simpa using hc.2.1⟩
        · have hb := hcb.2.2 j (by omega) hjc
          have hne : ((fT c).toParentListAux base nextIdx).getD j 0 ≠ base := by omega
          refine ⟨.inr hb.1, hb.2, ?_⟩
          simp only [hne, ↓reduceIte]; rw [getD_append_left _ _ _ (by omega)]
          exact hc.2.2 base nextIdx j (by omega) hjc
      · rw [getD_append_right _ _ _ (by omega), hcb.1, getD_append_right _ _ _ (by omega),
          ← hc.1]
        obtain ⟨h1, _, hpar⟩ := hr.2.2 (j - (fT c).size) (by omega)
        refine ⟨h1.imp_right (by omega), by omega, ?_⟩; rw [hpar]; split_ifs with hpb
        · rfl
        · have hge := h1.resolve_left hpb
          rw [getD_append_right _ _ _ (by omega), ← hc.1]; congr 1; omega

private lemma toParentListAux_spec (t : RTree) :
    ∀ p base, (t.toParentListAux p base).length = t.size ∧
      (t.toParentListAux p base).getD 0 0 = p ∧ ∀ k, 0 < k → k < t.size →
        base ≤ (t.toParentListAux p base).getD k 0 ∧
        (t.toParentListAux p base).getD k 0 < base + k :=
  RTree.ind (P := fun x ↦ ∀ p base, (x.toParentListAux p base).length = x.size ∧
      (x.toParentListAux p base).getD 0 0 = p ∧ ∀ k, 0 < k → k < x.size →
        base ≤ (x.toParentListAux p base).getD k 0 ∧ (x.toParentListAux p base).getD k 0 < base + k)
    (fun cs ih p base ↦ by
      have hc := children_parent_rel (m := 0) (fun _ ↦ 0) 0 base id
        (fun c ↦ List.replicate c.size 0) cs (base + 1) (by omega) (fun c hc ↦ ih c hc)
        (fun _ _ ↦ ⟨by simp, rfl, fun _ _ _ _ _ ↦ Fin.ext (by omega)⟩)
      simp only [List.map_id, Function.comp_id] at hc
      refine ⟨by rw [RTree.toParentListAux, List.length_cons, RTree.size_node, hc.1]; omega, rfl,
        fun k hk0 hk ↦ ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [RTree.toParentListAux, List.getD_cons_succ]; rw [RTree.size_node] at hk
      obtain ⟨h1, hlt, _⟩ := hc.2.2 j (by omega); omega) t

/-- Length of `t.toParentList` equals `t.size`. -/
theorem RTree.length_toParentList (t : RTree) : t.toParentList.length = t.size :=
  (toParentListAux_spec t 0 0).1

/-- Every non-root entry in `t.toParentList` is strictly less than its index. -/
theorem RTree.toParentList_getD_lt (t : RTree) {k : ℕ} (hk0 : 0 < k) (hk : k < t.size) :
    t.toParentList.getD k 0 < k := by
  simpa [RTree.toParentList] using ((toParentListAux_spec t 0 0).2.2 k hk0 hk).2

/-! #### Acyclic parent-map canonicalization -/

private inductive Reach {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → Prop
  | refl (u) : Reach parent u u
  | step {u v} (hv : 0 < v.val) (h : Reach parent u (parent v)) : Reach parent u v

private lemma reach_zero {m : ℕ} {parent : Fin (m + 1) → Fin (m + 1)}
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) (v : Fin (m + 1)) :
    Reach parent 0 v := by
  induction hk : v.val using Nat.strongRecOn generalizing v with
  | ind k ih =>
      by_cases hv : v.val = 0
      · rw [show v = 0 from Fin.ext hv]; exact .refl 0
      · have hp : 0 < v.val := Nat.pos_of_ne_zero hv
        exact .step hp (ih (parent v).val (hk ▸ hpar v hp) (parent v) rfl)

private lemma reach_le {m : ℕ} {parent : Fin (m + 1) → Fin (m + 1)}
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) {u v : Fin (m + 1)}
    (h : Reach parent u v) : u.val ≤ v.val := by
  induction h with | refl => exact le_rfl | step hv _ ih => exact le_trans ih (hpar _ hv).le

private lemma reach_unique_child {m : ℕ} {parent : Fin (m + 1) → Fin (m + 1)}
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val)
    {a b x : Fin (m + 1)} (ha : 0 < a.val) (hb : 0 < b.val) (heq : parent b = parent a)
    (hax : Reach parent a x) (hbx : Reach parent b x) : a = b := by
  induction hk : x.val using Nat.strongRecOn generalizing x with
  | ind k ih =>
      cases hax with
      | refl => cases hbx with
        | refl => rfl
        | step _ hbx' =>
            have h1 := reach_le hpar hbx'; rw [← heq] at h1; have h2 := hpar b hb; omega
      | step ha' hax' => cases hbx with
        | refl =>
            have h1 := reach_le hpar hax'; rw [heq] at h1; have h2 := hpar a ha; omega
        | step _ hbx' => exact ih (parent x).val (hk ▸ hpar x ha') hax' hbx' rfl

private lemma reach_iff {m : ℕ} {parent : Fin (m + 1) → Fin (m + 1)} {u v : Fin (m + 1)} :
    Reach parent u v ↔ v = u ∨ ∃ c, 0 < c.val ∧ parent c = u ∧ Reach parent c v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @step w hw _ ih =>
        rcases ih with rfl | ⟨c, hc, hp, hcw⟩
        · exact .inr ⟨w, hw, rfl, .refl w⟩
        · exact .inr ⟨c, hc, hp, .step hw hcw⟩
  · rcases h with rfl | ⟨c, hc, rfl, hcv⟩
    · exact .refl _
    · induction hcv with | refl => exact .step hc (.refl _) | step hw _ ih => exact .step hw ih

private structure IsTreeRep {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1)) (u : Fin (m + 1))
    (t : RTree) (L : List (Fin (m + 1))) : Prop where
  sorted : t.isSorted = true
  size_eq : t.size = L.length
  nodup : L.Nodup
  head_eq : L.getD 0 0 = u
  mem_iff : ∀ x, x ∈ L ↔ Reach parent u x
  parent_rel : ∀ p base k, 0 < k → k < L.length →
    parent (L.getD k 0) = L.getD ((t.toParentListAux p base).getD k 0 - base) 0

private lemma exists_sorted_tree_at {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) :
    ∀ (d : ℕ) (u : Fin (m + 1)), m - u.val = d →
      ∃ (t : RTree) (L : List (Fin (m + 1))), IsTreeRep parent u t L := by
  classical
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
      intro u hd
      let C := (List.finRange (m + 1)).filter fun c ↦ decide (0 < c.val ∧ parent c = u)
      have hC : ∀ c, c ∈ C ↔ 0 < c.val ∧ parent c = u := fun c ↦ by simp [C]
      have hsub : ∀ c ∈ C, ∃ t L, IsTreeRep parent c t L := fun c hc ↦ by
        obtain ⟨hcp, hcu⟩ := (hC c).mp hc; have := hpar c hcp; rw [hcu] at this
        exact ih (m - c.val) (by omega) c rfl
      let tOf (c : Fin (m + 1)) : RTree := if hc : c ∈ C then (hsub c hc).choose else .node []
      let lOf (c : Fin (m + 1)) : List (Fin (m + 1)) :=
        if hc : c ∈ C then (hsub c hc).choose_spec.choose else []
      have hsp : ∀ c (hc : c ∈ C), IsTreeRep parent c (tOf c) (lOf c) := fun c hc ↦ by
        simp only [tOf, lOf, hc, ↓reduceDIte]; exact (hsub c hc).choose_spec.choose_spec
      let cs := C.mergeSort fun a b ↦ (tOf a).le (tOf b)
      have hperm : cs.Perm C := List.mergeSort_perm _ _
      have hnd : cs.Nodup := hperm.nodup_iff.mpr ((List.nodup_finRange _).filter _)
      have hmem : ∀ c, c ∈ cs ↔ c ∈ C := fun _ ↦ hperm.mem_iff
      let t : RTree := .node (cs.map tOf); let L : List (Fin (m + 1)) := u :: (cs.map lOf).flatten
      have hL_mem : ∀ x, x ∈ L ↔ Reach parent u x := fun x ↦ by
        rw [reach_iff]; simp only [L, List.mem_cons, List.mem_flatten, List.mem_map]
        refine ⟨by rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hx⟩)
                   · exact .inl rfl
                   · exact .inr ⟨c, ((hC c).mp ((hmem c).mp hc)).1,
                       ((hC c).mp ((hmem c).mp hc)).2, ((hsp c ((hmem c).mp hc)).mem_iff x).mp hx⟩,
          by rintro (rfl | ⟨c, hcp, hcu, hcx⟩)
             · exact .inl rfl
             · have hcC := (hC c).mpr ⟨hcp, hcu⟩
               exact .inr ⟨lOf c, ⟨c, (hmem c).mpr hcC, rfl⟩, ((hsp c hcC).mem_iff x).mpr hcx⟩⟩
      have hL_nd : L.Nodup := List.nodup_cons.mpr ⟨by
        simp only [List.mem_flatten, List.mem_map, not_exists, not_and]
        rintro _ ⟨c, hc, rfl⟩ huc; have hcC := (hmem c).mp hc
        obtain ⟨hcp, hcu⟩ := (hC c).mp hcC
        have := reach_le hpar (((hsp c hcC).mem_iff u).mp huc); have := hpar c hcp; omega,
        List.nodup_flatten.mpr ⟨fun l hl ↦ by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl; exact (hsp c ((hmem c).mp hc)).nodup,
          List.pairwise_map.mpr (hnd.imp_of_mem fun {a b} ha hb hab x hxa hxb ↦ by
            have haC := (hmem a).mp ha; have hbC := (hmem b).mp hb
            exact hab (reach_unique_child hpar ((hC a).mp haC).1 ((hC b).mp hbC).1
              (((hC b).mp hbC).2.trans ((hC a).mp haC).2.symm)
              (((hsp a haC).mem_iff x).mp hxa) (((hsp b hbC).mem_iff x).mp hxb)))⟩⟩
      have ht_size : t.size = L.length := by
        simp only [t, L, RTree.size_node, List.length_cons, List.length_flatten, List.map_map]
        have : (cs.map (RTree.size ∘ tOf)).sum = (cs.map (List.length ∘ lOf)).sum :=
          congrArg List.sum (List.map_congr_left fun c hc ↦ (hsp c ((hmem c).mp hc)).size_eq)
        omega
      refine ⟨t, L, by rw [RTree.isSorted_node, Bool.and_eq_true]; exact ⟨mergeSort_isChainLe C tOf,
          List.all_eq_true.mpr fun w hw ↦ by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw; exact (hsp c ((hmem c).mp hc)).sorted⟩,
        ht_size, hL_nd, rfl, hL_mem, fun p base k hk0 hk ↦ ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hrel := children_parent_rel parent u base tOf lOf cs (base + 1) (by omega)
        (fun c _ ↦ toParentListAux_spec (tOf c)) fun c hc ↦ by
          have hcC := (hmem c).mp hc; have hs := hsp c hcC
          exact ⟨hs.size_eq, by rw [hs.head_eq]; exact ((hC c).mp hcC).2,
            fun p' b' k' hk0' hk' ↦ hs.parent_rel p' b' k' hk0' (hs.size_eq ▸ hk')⟩
      simp only [t, L, RTree.toParentListAux, List.getD_cons_succ]
      have hj_lt : j < (cs.map (RTree.size ∘ tOf)).sum := by
        have : L.length = 1 + (cs.map (RTree.size ∘ tOf)).sum := by
          simp only [L, List.length_cons]; rw [hrel.2.1]; omega
        omega
      obtain ⟨h1, _, hpar_j⟩ := hrel.2.2 j hj_lt
      set pIdx := (RTree.toParentListAux.toParentListChildren base (base + 1) (cs.map tOf)).getD j 0
      rw [hpar_j]; split_ifs with hpb
      · rw [hpb, Nat.sub_self, List.getD_cons_zero]
      · have hge := h1.resolve_left hpb
        rw [show pIdx - base = (pIdx - (base + 1)) + 1 by omega, List.getD_cons_succ]

/-- **Rooted-tree canonicalization**: any lower-triangular parent assignment on `m + 1` vertices
is conjugate via a root-fixing bijection `σ` to `t.toParentList` for some
`t ∈ allSortedRTrees (m + 1)`. -/
theorem exists_perm_eq_sorted_tree {m : ℕ} (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) :
    ∃ (t : RTree) (_ : t ∈ allSortedRTrees (m + 1)) (σ : Fin (m + 1) ≃ Fin (m + 1)),
      σ 0 = 0 ∧ ∀ i : Fin (m + 1), 0 < i.val →
        ∃ hp : t.toParentList.getD i.val 0 < i.val,
          (parent (σ i)).val = (σ ⟨t.toParentList.getD i.val 0, lt_trans hp i.isLt⟩).val := by
  obtain ⟨t, L, hrep⟩ := exists_sorted_tree_at parent hpar m 0 (by simp)
  have htf : L.toFinset = Finset.univ := by ext x; simp [hrep.mem_iff, reach_zero hpar]
  have hlen : L.length = m + 1 := by
    rw [← List.toFinset_card_of_nodup hrep.nodup, htf, Finset.card_fin]
  have htsize : t.size = m + 1 := hrep.size_eq.trans hlen
  let f : Fin (m + 1) → Fin (m + 1) := fun i ↦ L.getD i.val 0
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hi : i.val < L.length := by omega
    have hj : j.val < L.length := by omega
    simp only [f, List.getD_eq_getElem?_getD, hi, hj, getElem?_pos, Option.getD_some] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hrep.nodup).mp hij)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨t, mem_allSortedRTrees_of_isSorted t hrep.sorted htsize, σ, hrep.head_eq,
    fun i hi ↦ ⟨t.toParentList_getD_lt hi (by omega), ?_⟩⟩
  have hr := hrep.parent_rel 0 0 i.val hi (by omega); simp only [Nat.sub_zero] at hr
  exact congrArg Fin.val hr

/-- Certificate checker for a canonical rooted tree `t`: checks length `m + 1`, positivity of
`c_1, ..., c_m`, and exact Schur-complement positive definiteness of `twoShadowQuadList`. -/
def checkCertForTree (m : ℕ) (t : RTree) (cList : List ℤ) : Bool :=
  decide (cList.length = m + 1) &&
  ((List.range m).all fun i ↦ decide (0 < cList.getD (i + 1) 0)) &&
  checkSchurPD m (twoShadowQuadList m t.toParentList cList)

/-- Characterization of a passing `checkCertForTree` certificate. -/
theorem checkCertForTree_eq_true_iff {m : ℕ} {t : RTree} {cList : List ℤ} :
    checkCertForTree m t cList = true ↔
      cList.length = m + 1 ∧
      (∀ i < m, 0 < cList.getD (i + 1) 0) ∧
      checkSchurPD m (twoShadowQuadList m t.toParentList cList) = true := by
  simp only [checkCertForTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc]

/-- **Master Section 5 certificate theorem**: if `cert` passes `checkCertForTree` for every
canonical rooted tree in `allSortedRTrees (m + 1)`, then no lower-triangular shadowing parent
assignment on `m + 1` vertices admits a zero-sum nonzero configuration in any real inner product
space `E`. -/
theorem no_balanced_solution_of_cert_all_trees
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (cert : RTree → List ℤ)
    (hcert : (allSortedRTrees (m + 1)).all (fun t ↦ checkCertForTree m t (cert t)) = true)
    (parent : Fin (m + 1) → Fin (m + 1))
    (hpar : ∀ i : Fin (m + 1), 0 < i.val → (parent i).val < i.val) :
    ¬ ∃ v : Fin (m + 1) → E, v ⟨0, by omega⟩ ≠ 0 ∧ (∑ i : Fin (m + 1), v i = 0) ∧
        ∀ i : Fin (m + 1), 0 < i.val → WeakVertexShadows (v i) (v (parent i)) := by
  rintro ⟨v, hv0, hsum, hsh⟩
  obtain ⟨t, ht_mem, σ, hσ0, hσpar⟩ := exists_perm_eq_sorted_tree parent hpar
  have hchk_t := (List.all_eq_true.mp hcert) t ht_mem
  simp only [checkCertForTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk_t
  obtain ⟨⟨_, hcpos_list⟩, hschur⟩ := hchk_t
  let parent' : Fin (m + 1) → Fin (m + 1) := fun i ↦
    if hi : 0 < i.val then ⟨t.toParentList.getD i.val 0, lt_trans (hσpar i hi).1 i.isLt⟩ else 0
  have hpar' : ∀ i : Fin (m + 1), 0 < i.val → (parent' i).val < i.val := fun i hi ↦ by
    simp only [parent', hi, ↓reduceDIte]; exact (hσpar i hi).1
  have hp_match : ∀ i : Fin (m + 1), t.toParentList.getD i.val 0 = (parent' i).val := fun i ↦ by
    dsimp only [parent']; split_ifs with hi
    · rfl
    · rw [show i.val = 0 by omega]; cases t; rfl
  let c : Fin (m + 1) → ℤ := fun i ↦ (cert t).getD i.val 0
  have hcpos : ∀ i : Fin (m + 1), 0 < i.val → 0 < c i := fun i hi ↦ by
    simpa [c, show i.val - 1 + 1 = i.val by omega] using hcpos_list (i.val - 1) (by omega)
  refine no_balanced_solution_of_checkSchurPD (E := E) (by omega) parent' hpar' c hcpos
    t.toParentList (cert t) hp_match (fun _ ↦ rfl) hschur ⟨fun i ↦ v (σ i),
      by simpa [hσ0] using hv0, by rw [Equiv.sum_comp σ v]; exact hsum, fun i hi ↦ ?_⟩
  have hσi_pos : 0 < (σ i).val := Nat.pos_of_ne_zero fun hz ↦
    hi.ne' (congrArg Fin.val (σ.injective ((Fin.ext hz).trans hσ0.symm)))
  obtain ⟨_, heq⟩ := hσpar i hi
  have hpar_eq : parent (σ i) = σ (parent' i) := by
    apply Fin.ext; rw [heq]; congr 1; apply Fin.ext; simp only [parent', hi, ↓reduceDIte]
  dsimp only; rw [← hpar_eq]; exact hsh (σ i) hσi_pos

end Papers.arxiv_2103_12769
