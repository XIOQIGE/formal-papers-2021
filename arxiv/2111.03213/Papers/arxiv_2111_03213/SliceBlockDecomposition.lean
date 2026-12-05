module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.JohnsonOperators

import Mathlib.Data.Fin.Embedding

/-!
# Last-Coordinate Block Decomposition on `Fin (n + 1)` Slices

This module formalizes the last-coordinate block decomposition of `Johnson.Space (Fin (n + 1)) k`
and its incidence operators `upOp`, `downOp`, `iterUpOp`, and `iterDownOp` for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Slice embeddings and binary block split**: `castSuccSlice`, `insertLastSlice`, preimages
   `preimageCastSuccZero` / `preimageCastSuccOne`, equivalence `sliceSuccEquivSum`, and sum
   splitting `sum_slice_succ`.
2. **Orthogonal embeddings and projections**: `embedLastZero`, `embedLastOne`, `projLastZero`,
   `projLastOne`, orthogonal block decomposition `eq_embedLastZero_add_embedLastOne`, inner-product
   and Pythagorean identities `inner_space_fin_succ`, `norm_sq_fin_succ`, and adjointness.
3. **Block operator formulas**: exact block identities for `upOp`, `downOp`, `iterUpOp`, and
   `iterDownOp` along `embedLastZero` and `embedLastOne`.

## Main declarations

- `Papers.arxiv_2111_03213.castSuccSlice`, `Papers.arxiv_2111_03213.insertLastSlice`,
  `Papers.arxiv_2111_03213.sliceSuccEquivSum`, `Papers.arxiv_2111_03213.sum_slice_succ`:
  last-coordinate slice splitting.
- `Papers.arxiv_2111_03213.embedLastZero`, `Papers.arxiv_2111_03213.embedLastOne`,
  `Papers.arxiv_2111_03213.projLastZero`, `Papers.arxiv_2111_03213.projLastOne`,
  `Papers.arxiv_2111_03213.eq_embedLastZero_add_embedLastOne`,
  `Papers.arxiv_2111_03213.inner_space_fin_succ`: orthogonal block embeddings and projections.
- `Papers.arxiv_2111_03213.upOp_embedLastZero`, `Papers.arxiv_2111_03213.upOp_embedLastOne`,
  `Papers.arxiv_2111_03213.downOp_embedLastZero`,
  `Papers.arxiv_2111_03213.downOp_one_embedLastOne`,
  `Papers.arxiv_2111_03213.downOp_succ_succ_embedLastOne`,
  `Papers.arxiv_2111_03213.iterUpOp_succ_embedLastZero`,
  `Papers.arxiv_2111_03213.iterUpOp_succ_embedLastOne`,
  `Papers.arxiv_2111_03213.projLastZero_iterDownOp_succ`,
  `Papers.arxiv_2111_03213.projLastOne_iterDownOp_succ_succ`: block action of incidence
  operators.

## Source correspondence

From `slicenew.tex` (`arXiv:2111.03213v1`), Sections 3.1 and 4:
- Block decomposition of $P^{\downarrow}_{n, k}$ and $P^{\uparrow}_{n, i, k}$ along the last
  coordinate (lines 390–397, 623–653): `embedLastZero`, `embedLastOne`, `projLastZero`,
  `projLastOne`, `downOp_embedLastZero`, `downOp_one_embedLastOne`,
  `downOp_succ_succ_embedLastOne`, `iterUpOp_succ_embedLastZero`, `iterUpOp_succ_embedLastOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson
open scoped RealInnerProductSpace

section FinBlockDecomposition

/-- Embed a `k`-slice of `Fin n` into `Johnson.Slice (Fin (n + 1)) k` via `Fin.castSuccEmb`. -/
def castSuccSlice {n k : ℕ} (S : Slice (Fin n) k) : Slice (Fin (n + 1)) k :=
  ⟨S.1.map Fin.castSuccEmb, by simp [S.2]⟩

/-- Embed a `k`-slice of `Fin n` into `Johnson.Slice (Fin (n + 1)) (k + 1)` by inserting
`Fin.last n`. -/
def insertLastSlice {n k : ℕ} (S : Slice (Fin n) k) : Slice (Fin (n + 1)) (k + 1) :=
  ⟨insert (Fin.last n) (S.1.map Fin.castSuccEmb), by
    rw [card_insert_of_notMem (by simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]), card_map, S.2]⟩

@[simp, grind =]
theorem castSuccSlice_val {n k : ℕ} (S : Slice (Fin n) k) :
    (castSuccSlice S).1 = S.1.map Fin.castSuccEmb := by rfl

@[simp, grind =]
theorem insertLastSlice_val {n k : ℕ} (S : Slice (Fin n) k) :
    (insertLastSlice S).1 = insert (Fin.last n) (S.1.map Fin.castSuccEmb) := by rfl

/-- `Fin.last n` is never a member of `castSuccSlice S`. -/
theorem last_notMem_castSuccSlice {n k : ℕ} (S : Slice (Fin n) k) :
    Fin.last n ∉ (castSuccSlice S).1 := by simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]

/-- `Fin.last n` is always a member of `insertLastSlice S`. -/
theorem last_mem_insertLastSlice {n k : ℕ} (S : Slice (Fin n) k) :
    Fin.last n ∈ (insertLastSlice S).1 := mem_insert_self _ _

private lemma map_castSucc_preimage {n : ℕ} (A : Finset (Fin (n + 1))) :
    (A.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn).map Fin.castSuccEmb =
      A.erase (Fin.last n) := by
  ext y; simp only [mem_map, mem_preimage, Fin.coe_castSuccEmb, mem_erase]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨Fin.ne_of_lt (Fin.castSucc_lt_last _), hx⟩,
    fun ⟨hy_ne, hyA⟩ ↦ by obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hy_ne; exact ⟨x, hyA, rfl⟩⟩

/-- Cardinality of the `Fin.castSuccEmb`-preimage of a `k`-slice omitting `Fin.last n`. -/
theorem card_preimage_castSucc_of_notMem {n k : ℕ} (A : Slice (Fin (n + 1)) k)
    (hA : Fin.last n ∉ A.1) :
    #(A.1.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn) = k := by
  have h := congrArg Finset.card (map_castSucc_preimage A.1)
  rw [card_map, erase_eq_of_notMem hA, A.2] at h; exact h

/-- Cardinality of the `Fin.castSuccEmb`-preimage of a `(k + 1)`-slice containing `Fin.last n`. -/
theorem card_preimage_castSucc_of_mem {n k : ℕ} (A : Slice (Fin (n + 1)) (k + 1))
    (hA : Fin.last n ∈ A.1) :
    #(A.1.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn) = k := by
  have h := congrArg Finset.card (map_castSucc_preimage A.1)
  rw [card_map, card_erase_of_mem hA, A.2] at h; omega

/-- Preimage of a `Fin (n + 1)` slice omitting `Fin.last n` as a `Johnson.Slice (Fin n) k`. -/
noncomputable def preimageCastSuccZero {n k : ℕ} (A : Slice (Fin (n + 1)) k)
    (hA : Fin.last n ∉ A.1) : Slice (Fin n) k :=
  ⟨A.1.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn,
    card_preimage_castSucc_of_notMem A hA⟩

/-- Preimage of a `Fin (n + 1)` slice containing `Fin.last n` as a `Johnson.Slice (Fin n) k`. -/
noncomputable def preimageCastSuccOne {n k : ℕ} (A : Slice (Fin (n + 1)) (k + 1))
    (hA : Fin.last n ∈ A.1) : Slice (Fin n) k :=
  ⟨A.1.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn,
    card_preimage_castSucc_of_mem A hA⟩

@[simp] theorem preimageCastSuccZero_castSuccSlice {n k : ℕ} (S : Slice (Fin n) k)
    (h : Fin.last n ∉ (castSuccSlice S).1) :
    preimageCastSuccZero (castSuccSlice S) h = S :=
  Subtype.ext (preimage_map Fin.castSuccEmb S.1)

@[simp] theorem preimageCastSuccOne_insertLastSlice {n k : ℕ} (S : Slice (Fin n) k)
    (h : Fin.last n ∈ (insertLastSlice S).1) :
    preimageCastSuccOne (insertLastSlice S) h = S := by
  rw [Subtype.ext_iff]; ext x
  simp [preimageCastSuccOne, Fin.ne_of_lt (Fin.castSucc_lt_last _)]

/-- Canonical equivalence splitting `Johnson.Slice (Fin (n + 1)) (k + 1)` into slices omitting
`Fin.last n` and slices containing `Fin.last n`. -/
noncomputable def sliceSuccEquivSum (n k : ℕ) :
    Slice (Fin (n + 1)) (k + 1) ≃ Slice (Fin n) (k + 1) ⊕ Slice (Fin n) k where
  toFun A :=
    if h : Fin.last n ∈ A.1 then .inr (preimageCastSuccOne A h)
    else .inl (preimageCastSuccZero A h)
  invFun | .inl S => castSuccSlice S | .inr S => insertLastSlice S
  left_inv A := by
    by_cases h : Fin.last n ∈ A.1
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext <| by
        rw [insertLastSlice_val, preimageCastSuccOne, map_castSucc_preimage, insert_erase h]
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext <| by
        rw [castSuccSlice_val, preimageCastSuccZero, map_castSucc_preimage, erase_eq_of_notMem h]
  right_inv | .inl S => by simp | .inr S => by simp

@[simp, grind =] theorem sliceSuccEquivSum_symm_inl (n k : ℕ) (S : Slice (Fin n) (k + 1)) :
    (sliceSuccEquivSum n k).symm (.inl S) = castSuccSlice S := by rfl

@[simp, grind =] theorem sliceSuccEquivSum_symm_inr (n k : ℕ) (S : Slice (Fin n) k) :
    (sliceSuccEquivSum n k).symm (.inr S) = insertLastSlice S := by rfl

/-- Splitting a sum over `Johnson.Slice (Fin (n + 1)) (k + 1)` into slices omitting `Fin.last n`
and slices containing `Fin.last n`. -/
theorem sum_slice_succ {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Slice (Fin (n + 1)) (k + 1) → M) :
    ∑ A : Slice (Fin (n + 1)) (k + 1), g A =
      (∑ S : Slice (Fin n) (k + 1), g (castSuccSlice S)) +
        ∑ S : Slice (Fin n) k, g (insertLastSlice S) := by
  rw [← (sliceSuccEquivSum n k).symm.sum_comp, Fintype.sum_sum_type]; rfl

/-- Extension-by-zero embedding from `Johnson.Space (Fin n) k` to the `x_n = 0` block of
`Johnson.Space (Fin (n + 1)) k`. -/
noncomputable def embedLastZero {n k : ℕ} : Space (Fin n) k →ₗ[ℝ] Space (Fin (n + 1)) k where
  toFun u := WithLp.toLp 2 fun A : Slice (Fin (n + 1)) k ↦
    if h : Fin.last n ∉ A.1 then u (preimageCastSuccZero A h) else 0
  map_add' _ _ := by ext A; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext A; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Definitional unfolding of `embedLastZero`. -/
theorem embedLastZero_def {n k : ℕ} (u : Space (Fin n) k) :
    embedLastZero u = WithLp.toLp 2 fun A : Slice (Fin (n + 1)) k ↦
      if h : Fin.last n ∉ A.1 then u (preimageCastSuccZero A h) else 0 := by rfl

/-- Coordinate evaluation of `embedLastZero`. -/
theorem embedLastZero_apply {n k : ℕ} (u : Space (Fin n) k) (A : Slice (Fin (n + 1)) k) :
    embedLastZero u A =
      if h : Fin.last n ∉ A.1 then u (preimageCastSuccZero A h) else 0 := by rfl

@[simp, grind =] theorem embedLastZero_apply_castSucc {n k : ℕ} (u : Space (Fin n) k)
    (S : Slice (Fin n) k) : embedLastZero u (castSuccSlice S) = u S := by simp [embedLastZero_apply]

@[simp, grind =] theorem embedLastZero_apply_insert {n k : ℕ} (u : Space (Fin n) (k + 1))
    (S : Slice (Fin n) k) : embedLastZero u (insertLastSlice S) = 0 := by simp [embedLastZero_apply]

/-- Extension-by-zero embedding from `Johnson.Space (Fin n) k` to the `x_n = 1` block of
`Johnson.Space (Fin (n + 1)) (k + 1)`. -/
noncomputable def embedLastOne {n k : ℕ} :
    Space (Fin n) k →ₗ[ℝ] Space (Fin (n + 1)) (k + 1) where
  toFun w := WithLp.toLp 2 fun A : Slice (Fin (n + 1)) (k + 1) ↦
    if h : Fin.last n ∈ A.1 then w (preimageCastSuccOne A h) else 0
  map_add' _ _ := by ext A; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext A; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Definitional unfolding of `embedLastOne`. -/
theorem embedLastOne_def {n k : ℕ} (w : Space (Fin n) k) :
    embedLastOne w = WithLp.toLp 2 fun A : Slice (Fin (n + 1)) (k + 1) ↦
      if h : Fin.last n ∈ A.1 then w (preimageCastSuccOne A h) else 0 := by rfl

/-- Coordinate evaluation of `embedLastOne`. -/
theorem embedLastOne_apply {n k : ℕ} (w : Space (Fin n) k) (A : Slice (Fin (n + 1)) (k + 1)) :
    embedLastOne w A =
      if h : Fin.last n ∈ A.1 then w (preimageCastSuccOne A h) else 0 := by rfl

@[simp, grind =] theorem embedLastOne_apply_castSucc {n k : ℕ} (w : Space (Fin n) k)
    (S : Slice (Fin n) (k + 1)) :
    embedLastOne w (castSuccSlice S) = 0 := by simp [embedLastOne_apply]

@[simp, grind =] theorem embedLastOne_apply_insert {n k : ℕ} (w : Space (Fin n) k)
    (S : Slice (Fin n) k) : embedLastOne w (insertLastSlice S) = w S := by simp [embedLastOne_apply]

/-- Restriction projection onto the `x_n = 0` block: `projLastZero f S = f (castSuccSlice S)`. -/
noncomputable def projLastZero {n k : ℕ} : Space (Fin (n + 1)) k →ₗ[ℝ] Space (Fin n) k where
  toFun f := WithLp.toLp 2 fun S : Slice (Fin n) k ↦ f (castSuccSlice S)
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

/-- Definitional unfolding of `projLastZero`. -/
theorem projLastZero_def {n k : ℕ} (f : Space (Fin (n + 1)) k) :
    projLastZero f = WithLp.toLp 2 fun S : Slice (Fin n) k ↦ f (castSuccSlice S) := by rfl

@[simp, grind =] theorem projLastZero_apply {n k : ℕ} (f : Space (Fin (n + 1)) k)
    (S : Slice (Fin n) k) : projLastZero f S = f (castSuccSlice S) := by rfl

/-- Restriction projection onto the `x_n = 1` block: `projLastOne f S = f (insertLastSlice S)`. -/
noncomputable def projLastOne {n k : ℕ} :
    Space (Fin (n + 1)) (k + 1) →ₗ[ℝ] Space (Fin n) k where
  toFun f := WithLp.toLp 2 fun S : Slice (Fin n) k ↦ f (insertLastSlice S)
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

/-- Definitional unfolding of `projLastOne`. -/
theorem projLastOne_def {n k : ℕ} (f : Space (Fin (n + 1)) (k + 1)) :
    projLastOne f = WithLp.toLp 2 fun S : Slice (Fin n) k ↦ f (insertLastSlice S) := by rfl

@[simp, grind =] theorem projLastOne_apply {n k : ℕ} (f : Space (Fin (n + 1)) (k + 1))
    (S : Slice (Fin n) k) : projLastOne f S = f (insertLastSlice S) := by rfl

@[simp] theorem projLastZero_embedLastZero {n k : ℕ} (u : Space (Fin n) k) :
    projLastZero (embedLastZero u) = u := by ext S; simp

@[simp] theorem projLastZero_embedLastOne {n k : ℕ} (w : Space (Fin n) k) :
    projLastZero (embedLastOne w) = 0 := by ext S; simp

@[simp] theorem projLastOne_embedLastZero {n k : ℕ} (u : Space (Fin n) (k + 1)) :
    projLastOne (embedLastZero u) = 0 := by ext S; simp

@[simp] theorem projLastOne_embedLastOne {n k : ℕ} (w : Space (Fin n) k) :
    projLastOne (embedLastOne w) = w := by ext S; simp

/-- At `k = 0`, every vector in `Johnson.Space (Fin (n + 1)) 0` equals
`embedLastZero (projLastZero f)`. -/
theorem eq_embedLastZero_projLastZero {n : ℕ} (f : Space (Fin (n + 1)) 0) :
    f = embedLastZero (projLastZero f) := by
  ext A
  have hA : A = castSuccSlice (⟨∅, rfl⟩ : Slice (Fin n) 0) :=
    Subtype.ext (by simp [card_eq_zero.mp A.2])
  rw [hA, embedLastZero_apply_castSucc, projLastZero_apply]

/-- Orthogonal block decomposition of `f : Johnson.Space (Fin (n + 1)) (k + 1)` into its
`x_n = 0` and `x_n = 1` restrictions. -/
theorem eq_embedLastZero_add_embedLastOne {n k : ℕ} (f : Space (Fin (n + 1)) (k + 1)) :
    f = embedLastZero (projLastZero f) + embedLastOne (projLastOne f) := by
  ext A
  obtain ⟨s, rfl⟩ := (sliceSuccEquivSum n k).symm.surjective A
  cases s with | inl S => simp | inr S => simp

/-- Inner product splitting along the last coordinate on `Johnson.Space (Fin (n + 1)) (k + 1)`. -/
theorem inner_space_fin_succ {n k : ℕ} (f₁ f₂ : Space (Fin (n + 1)) (k + 1)) :
    ⟪f₁, f₂⟫ = ⟪projLastZero f₁, projLastZero f₂⟫ + ⟪projLastOne f₁, projLastOne f₂⟫ := by
  simp only [inner_space_eq, projLastZero_apply, projLastOne_apply]
  exact sum_slice_succ fun A ↦ f₁ A * f₂ A

/-- Pythagorean norm identity along the last coordinate on
`Johnson.Space (Fin (n + 1)) (k + 1)`. -/
theorem norm_sq_fin_succ {n k : ℕ} (f : Space (Fin (n + 1)) (k + 1)) :
    ‖f‖ ^ 2 = ‖projLastZero f‖ ^ 2 + ‖projLastOne f‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_space_fin_succ]

@[simp]
theorem inner_embedLastZero_embedLastZero {n k : ℕ} (u₁ u₂ : Space (Fin n) k) :
    ⟪embedLastZero u₁, embedLastZero u₂⟫ = ⟪u₁, u₂⟫ := by
  cases k with
  | zero =>
    simp only [inner_space_eq]
    let a₀ : Slice (Fin (n + 1)) 0 := castSuccSlice (⟨∅, rfl⟩ : Slice (Fin n) 0)
    let s₀ : Slice (Fin n) 0 := ⟨∅, rfl⟩
    have h1 : ∀ A : Slice (Fin (n + 1)) 0, A = a₀ :=
      fun A ↦ Subtype.ext (by simp [a₀, card_eq_zero.mp A.2])
    have h2 : ∀ S : Slice (Fin n) 0, S = s₀ := fun S ↦ Subtype.ext (card_eq_zero.mp S.2)
    rw [Fintype.sum_eq_single a₀ (fun A hne ↦ absurd (h1 A) hne),
      Fintype.sum_eq_single s₀ (fun S hne ↦ absurd (h2 S) hne)]
    simp [a₀, s₀]
  | succ k => rw [inner_space_fin_succ]; simp

@[simp] theorem inner_embedLastOne_embedLastOne {n k : ℕ} (w₁ w₂ : Space (Fin n) k) :
    ⟪embedLastOne w₁, embedLastOne w₂⟫ = ⟪w₁, w₂⟫ := by rw [inner_space_fin_succ]; simp

@[simp] theorem inner_embedLastZero_embedLastOne {n k : ℕ}
    (u : Space (Fin n) (k + 1)) (w : Space (Fin n) k) :
    ⟪embedLastZero u, embedLastOne w⟫ = 0 := by rw [inner_space_fin_succ]; simp

@[simp] theorem inner_embedLastOne_embedLastZero {n k : ℕ}
    (w : Space (Fin n) k) (u : Space (Fin n) (k + 1)) :
    ⟪embedLastOne w, embedLastZero u⟫ = 0 := by
  rw [real_inner_comm, inner_embedLastZero_embedLastOne]

@[simp] theorem norm_embedLastZero {n k : ℕ} (u : Space (Fin n) k) :
    ‖embedLastZero u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_embedLastZero_embedLastZero]

@[simp] theorem norm_embedLastOne {n k : ℕ} (w : Space (Fin n) k) :
    ‖embedLastOne w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_embedLastOne_embedLastOne]

/-- Adjointness of `projLastZero` and `embedLastZero`. -/
theorem inner_projLastZero_eq_inner_embedLastZero {n k : ℕ}
    (f : Space (Fin (n + 1)) k) (u : Space (Fin n) k) :
    ⟪projLastZero f, u⟫ = ⟪f, embedLastZero u⟫ := by
  cases k with
  | zero => conv_rhs => rw [eq_embedLastZero_projLastZero f]; rw [inner_embedLastZero_embedLastZero]
  | succ k => rw [inner_space_fin_succ]; simp

/-- Adjointness of `projLastOne` and `embedLastOne`. -/
theorem inner_projLastOne_eq_inner_embedLastOne {n k : ℕ}
    (f : Space (Fin (n + 1)) (k + 1)) (w : Space (Fin n) k) :
    ⟪projLastOne f, w⟫ = ⟪f, embedLastOne w⟫ := by rw [inner_space_fin_succ]; simp

@[simp] theorem adjoint_embedLastZero {n k : ℕ} :
    (embedLastZero (n := n) (k := k)).adjoint = projLastZero := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; exact inner_projLastZero_eq_inner_embedLastZero

@[simp] theorem adjoint_projLastZero {n k : ℕ} :
    (projLastZero (n := n) (k := k)).adjoint = embedLastZero := by
  rw [← adjoint_embedLastZero, LinearMap.adjoint_adjoint]

@[simp] theorem adjoint_embedLastOne {n k : ℕ} :
    (embedLastOne (n := n) (k := k)).adjoint = projLastOne := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; exact inner_projLastOne_eq_inner_embedLastOne

@[simp] theorem adjoint_projLastOne {n k : ℕ} :
    (projLastOne (n := n) (k := k)).adjoint = embedLastOne := by
  rw [← adjoint_embedLastOne, LinearMap.adjoint_adjoint]

private lemma castSuccSlice_subset_castSuccSlice {n k j : ℕ}
    (S : Slice (Fin n) j) (T : Slice (Fin n) k) :
    (castSuccSlice S).1 ⊆ (castSuccSlice T).1 ↔ S.1 ⊆ T.1 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ map_subset_map.mpr h⟩
  simpa [Fin.coe_castSuccEmb] using h (mem_map_of_mem _ hx)

private lemma castSuccSlice_subset_insertLastSlice {n k j : ℕ}
    (S : Slice (Fin n) j) (T : Slice (Fin n) k) :
    (castSuccSlice S).1 ⊆ (insertLastSlice T).1 ↔ S.1 ⊆ T.1 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (map_subset_map.mpr h).trans (subset_insert _ _)⟩
  rcases mem_insert.mp (h (mem_map_of_mem _ hx)) with hlast | hT
  · exact absurd hlast (Fin.ne_of_lt (Fin.castSucc_lt_last _))
  · simpa [Fin.coe_castSuccEmb] using hT

private lemma not_insertLastSlice_subset_castSuccSlice {n k j : ℕ}
    (S : Slice (Fin n) j) (T : Slice (Fin n) k) :
    ¬ (insertLastSlice S).1 ⊆ (castSuccSlice T).1 :=
  fun h ↦ last_notMem_castSuccSlice T (h (last_mem_insertLastSlice S))

private lemma insertLastSlice_subset_insertLastSlice {n k j : ℕ}
    (S : Slice (Fin n) j) (T : Slice (Fin n) k) :
    (insertLastSlice S).1 ⊆ (insertLastSlice T).1 ↔ S.1 ⊆ T.1 := by
  rw [insertLastSlice_val, insertLastSlice_val, insert_subset_iff,
    and_iff_right (mem_insert_self _ _), ← castSuccSlice_val, ← insertLastSlice_val,
    castSuccSlice_subset_insertLastSlice]

@[simp] theorem projLastZero_upOp {n k : ℕ} (f : Space (Fin (n + 1)) k) :
    projLastZero (upOp k f) = upOp k (projLastZero f) := by
  refine PiLp.ext fun S ↦ ?_
  rw [projLastZero_apply, upOp_apply, upOp_apply]
  cases k with
  | zero =>
    let r₀ : Slice (Fin (n + 1)) 0 := castSuccSlice (⟨∅, rfl⟩ : Slice (Fin n) 0)
    let t₀ : Slice (Fin n) 0 := ⟨∅, rfl⟩
    have hR : ∀ R : Slice (Fin (n + 1)) 0, R = r₀ :=
      fun R ↦ Subtype.ext (by simp [r₀, card_eq_zero.mp R.2])
    have hT : ∀ T : Slice (Fin n) 0, T = t₀ := fun T ↦ Subtype.ext (card_eq_zero.mp T.2)
    rw [Fintype.sum_eq_single r₀ (fun R hne ↦ absurd (hR R) hne),
      Fintype.sum_eq_single t₀ (fun T hne ↦ absurd (hT T) hne)]
    simp [r₀, t₀]
  | succ m =>
    rw [sum_slice_succ]
    have hzero : (∑ T : Slice (Fin n) m,
        if (insertLastSlice T).1 ⊆ (castSuccSlice S).1 then f (insertLastSlice T) else 0) = 0 :=
      sum_eq_zero fun T _ ↦ ite_eq_right_of_eq_false _ _
        (eq_false (not_insertLastSlice_subset_castSuccSlice T S))
    rw [hzero, add_zero]
    refine sum_congr rfl fun T _ ↦ ?_
    simp only [castSuccSlice_subset_castSuccSlice, projLastZero_apply]

@[simp] theorem projLastOne_upOp_zero {n : ℕ} (f : Space (Fin (n + 1)) 0) :
    projLastOne (upOp 0 f) = projLastZero f := by
  refine PiLp.ext fun S ↦ ?_
  rw [projLastOne_apply, upOp_apply, projLastZero_apply]
  let r₀ : Slice (Fin (n + 1)) 0 := castSuccSlice (⟨∅, rfl⟩ : Slice (Fin n) 0)
  have hR : ∀ R : Slice (Fin (n + 1)) 0, R = r₀ :=
    fun R ↦ Subtype.ext (by simp [r₀, card_eq_zero.mp R.2])
  have hS : S = ⟨∅, rfl⟩ := Subtype.ext (card_eq_zero.mp S.2)
  rw [Fintype.sum_eq_single r₀ (fun R hne ↦ absurd (hR R) hne)]
  simp [r₀, hS]

@[simp] theorem projLastOne_upOp_succ {n k : ℕ} (f : Space (Fin (n + 1)) (k + 1)) :
    projLastOne (upOp (k + 1) f) = projLastZero f + upOp k (projLastOne f) := by
  refine PiLp.ext fun S ↦ ?_
  rw [WithLp.ofLp_add, Pi.add_apply, projLastOne_apply, upOp_apply, sum_slice_succ,
    projLastZero_apply, upOp_apply]
  congr 1
  · have hcong : ∀ T : Slice (Fin n) (k + 1),
        (if (castSuccSlice T).1 ⊆ (insertLastSlice S).1 then f (castSuccSlice T) else 0) =
          if T = S then f (castSuccSlice T) else 0 := fun T ↦ by
      simp only [castSuccSlice_subset_insertLastSlice]
      by_cases hTS : T = S
      · subst hTS; simp
      · have hnsub : ¬ T.1 ⊆ S.1 := fun h ↦
          hTS (Subtype.ext (eq_of_subset_of_card_le h (by rw [T.2, S.2])))
        simp [hTS, hnsub]
    simp_rw [hcong]; rw [Fintype.sum_eq_single S (fun T hTS ↦ by simp [hTS])]; simp
  · refine sum_congr rfl fun T _ ↦ ?_
    simp only [insertLastSlice_subset_insertLastSlice, projLastOne_apply]

/-- Block action of `upOp` on `embedLastZero`:
`upOp k (embedLastZero u) = embedLastZero (upOp k u) + embedLastOne u`. -/
theorem upOp_embedLastZero (n k : ℕ) (u : Space (Fin n) k) :
    upOp k (embedLastZero u) = embedLastZero (upOp k u) + embedLastOne u := by
  rw [eq_embedLastZero_add_embedLastOne (upOp k (embedLastZero u)), projLastZero_upOp,
    projLastZero_embedLastZero]
  cases k with
  | zero => rw [projLastOne_upOp_zero, projLastZero_embedLastZero]
  | succ k => rw [projLastOne_upOp_succ, projLastZero_embedLastZero, projLastOne_embedLastZero,
      map_zero, add_zero]

/-- Block action of `upOp` on `embedLastOne`:
`upOp (k + 1) (embedLastOne w) = embedLastOne (upOp k w)`. -/
theorem upOp_embedLastOne (n k : ℕ) (w : Space (Fin n) k) :
    upOp (k + 1) (embedLastOne w) = embedLastOne (upOp k w) := by
  rw [eq_embedLastZero_add_embedLastOne (upOp (k + 1) (embedLastOne w)), projLastZero_upOp,
    projLastZero_embedLastOne, map_zero, map_zero, zero_add, projLastOne_upOp_succ,
    projLastZero_embedLastOne, projLastOne_embedLastOne, zero_add]

/-- Block action of `downOp` on `embedLastZero`:
`downOp (k + 1) (embedLastZero u) = embedLastZero (downOp (k + 1) u)`. -/
theorem downOp_embedLastZero (n k : ℕ) (u : Space (Fin n) (k + 1)) :
    (downOp (k + 1) (embedLastZero u) : Space (Fin (n + 1)) k) =
      embedLastZero (downOp (k + 1) u : Space (Fin n) k) := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_downOp_eq_inner_upOp]
  cases k with
  | zero =>
    conv_lhs => rw [eq_embedLastZero_projLastZero f]
    conv_rhs => rw [eq_embedLastZero_projLastZero f]
    rw [upOp_embedLastZero, inner_add_right, inner_embedLastZero_embedLastZero,
      inner_embedLastZero_embedLastOne, add_zero, ← inner_downOp_eq_inner_upOp,
      inner_embedLastZero_embedLastZero]
  | succ m =>
    conv_lhs => rw [eq_embedLastZero_add_embedLastOne f]
    conv_rhs => rw [eq_embedLastZero_add_embedLastOne f]
    rw [map_add, upOp_embedLastZero, upOp_embedLastOne, inner_add_right, inner_add_right,
      inner_embedLastZero_embedLastZero, inner_embedLastZero_embedLastOne,
      inner_embedLastZero_embedLastOne, add_zero, add_zero, ← inner_downOp_eq_inner_upOp,
      inner_add_right, inner_embedLastZero_embedLastZero, inner_embedLastZero_embedLastOne,
      add_zero]

/-- Block action of `downOp 1` on `embedLastOne` (bottom block absent when `k = 1`):
`downOp 1 (embedLastOne w) = embedLastZero w`. -/
theorem downOp_one_embedLastOne (n : ℕ) (w : Space (Fin n) 0) :
    (downOp 1 (embedLastOne w) : Space (Fin (n + 1)) 0) = embedLastZero w := by
  refine ext_inner_right ℝ fun f ↦ ?_
  conv_lhs => rw [eq_embedLastZero_projLastZero f]
  conv_rhs => rw [eq_embedLastZero_projLastZero f]
  rw [inner_downOp_eq_inner_upOp, upOp_embedLastZero, inner_add_right,
    inner_embedLastOne_embedLastZero, inner_embedLastOne_embedLastOne, zero_add,
    inner_embedLastZero_embedLastZero]

/-- Block action of `downOp (k + 2)` on `embedLastOne`:
`downOp (k + 2) (embedLastOne w) = embedLastZero w + embedLastOne (downOp (k + 1) w)`. -/
theorem downOp_succ_succ_embedLastOne (n k : ℕ) (w : Space (Fin n) (k + 1)) :
    (downOp (k + 2) (embedLastOne w) : Space (Fin (n + 1)) (k + 1)) =
      embedLastZero w + embedLastOne (k := k) (downOp (k + 1) w) := by
  refine ext_inner_right ℝ fun f ↦ ?_
  conv_lhs => rw [eq_embedLastZero_add_embedLastOne f]
  conv_rhs => rw [eq_embedLastZero_add_embedLastOne f]
  rw [inner_downOp_eq_inner_upOp, map_add, upOp_embedLastZero, upOp_embedLastOne,
    inner_add_right, inner_add_right, inner_embedLastOne_embedLastZero,
    inner_embedLastOne_embedLastOne, inner_embedLastOne_embedLastOne, zero_add,
    ← inner_downOp_eq_inner_upOp, inner_add_left, inner_add_right, inner_add_right,
    inner_embedLastZero_embedLastZero, inner_embedLastZero_embedLastOne,
    inner_embedLastOne_embedLastZero, inner_embedLastOne_embedLastOne]
  ring

@[simp] theorem projLastZero_downOp_succ {n k : ℕ} (f : Space (Fin (n + 1)) (k + 1)) :
    projLastZero (k := k) (downOp (k + 1) f) =
      inclOp k (k + 1) (projLastZero f) + projLastOne f := by
  conv_lhs => rw [eq_embedLastZero_add_embedLastOne f]
  rw [map_add, downOp_embedLastZero]
  cases k with
  | zero =>
    rw [downOp_one_embedLastOne, map_add, projLastZero_embedLastZero, projLastZero_embedLastZero,
      ← downOp_succ_def]
  | succ k =>
    rw [downOp_succ_succ_embedLastOne, map_add, map_add, projLastZero_embedLastZero,
      projLastZero_embedLastZero, projLastZero_embedLastOne, add_zero, ← downOp_succ_def]

@[simp] theorem projLastOne_downOp_succ_succ {n k : ℕ} (f : Space (Fin (n + 1)) (k + 2)) :
    projLastOne (k := k) (downOp (k + 2) f) = inclOp k (k + 1) (projLastOne f) := by
  conv_lhs => rw [eq_embedLastZero_add_embedLastOne f]
  rw [map_add, downOp_embedLastZero, downOp_succ_succ_embedLastOne, map_add, map_add,
    projLastOne_embedLastZero, projLastOne_embedLastZero, projLastOne_embedLastOne,
    zero_add, zero_add, ← downOp_succ_def]

/-- Restriction of `iterUpOp i k (embedLastZero u)` to the `x_n = 0` block equals
`iterUpOp i k u`. -/
@[simp] theorem projLastZero_iterUpOp_embedLastZero (n i k : ℕ) (u : Space (Fin n) i) :
    projLastZero (iterUpOp i k (embedLastZero u)) = iterUpOp i k u := by
  induction k with
  | zero => cases i with | zero => simp | succ i => simp [iterUpOp_eq_zero_of_lt (Nat.succ_pos i)]
  | succ k ih =>
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · cases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
      | inl heq => subst heq; simp
      | inr hlt' => simp [iterUpOp_eq_zero_of_lt hlt']
    · rw [iterUpOp_succ_of_le le_rfl, iterUpOp_succ_of_le le_rfl]; simp
    · rw [iterUpOp_succ_of_le (by omega : i ≤ k), iterUpOp_succ_of_le (by omega : i ≤ k)]; simp [ih]

/-- Restriction of `iterUpOp i (k + 1) (embedLastZero u)` to the `x_n = 1` block equals
`((k + 1 - i : ℕ) : ℝ) • iterUpOp i k u`. -/
@[simp] theorem projLastOne_iterUpOp_succ_embedLastZero (n i k : ℕ) (u : Space (Fin n) i) :
    projLastOne (iterUpOp i (k + 1) (embedLastZero u)) =
      ((k + 1 - i : ℕ) : ℝ) • iterUpOp i k u := by
  induction k with
  | zero =>
    cases i with
    | zero => simp [iterUpOp_succ_of_le le_rfl]
    | succ i =>
      cases i with | zero => simp | succ i => simp [iterUpOp_eq_zero_of_lt (by omega : 1 < i + 2)]
  | succ k ih =>
    rcases lt_trichotomy (k + 1) i with hlt | heq | hgt
    · cases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
      | inl heq => subst heq; simp [iterUpOp_eq_zero_of_lt hlt]
      | inr hlt' =>
        simp [iterUpOp_eq_zero_of_lt hlt', iterUpOp_eq_zero_of_lt hlt,
          show k + 1 + 1 - i = 0 by omega]
    · subst heq; rw [iterUpOp_succ_of_le le_rfl]; simp
    · rw [iterUpOp_succ_of_le (by omega : i ≤ k + 1), LinearMap.comp_apply, projLastOne_upOp_succ,
        projLastZero_iterUpOp_embedLastZero, ih, map_smul]
      have hadd : (1 : ℝ) + ((k + 1 - i : ℕ) : ℝ) = ((k + 1 + 1 - i : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : i ≤ k + 1), Nat.cast_sub (by omega : i ≤ k + 1 + 1)]
        push_cast; ring
      calc iterUpOp i (k + 1) u + ((k + 1 - i : ℕ) : ℝ) • upOp k (iterUpOp i k u)
          = (1 : ℝ) • iterUpOp i (k + 1) u +
              ((k + 1 - i : ℕ) : ℝ) • iterUpOp i (k + 1) u := by
            rw [one_smul, ← LinearMap.comp_apply, ← iterUpOp_succ_of_le (by omega : i ≤ k)]
        _ = ((k + 1 + 1 - i : ℕ) : ℝ) • iterUpOp i (k + 1) u := by rw [← add_smul, hadd]

/-- Full block formula for `iterUpOp i (k + 1) (embedLastZero u)`. -/
theorem iterUpOp_succ_embedLastZero (n i k : ℕ) (u : Space (Fin n) i) :
    iterUpOp i (k + 1) (embedLastZero u) =
      embedLastZero (iterUpOp i (k + 1) u) +
        ((k + 1 - i : ℕ) : ℝ) • embedLastOne (iterUpOp i k u) := by
  rw [eq_embedLastZero_add_embedLastOne (iterUpOp i (k + 1) (embedLastZero u)),
    projLastZero_iterUpOp_embedLastZero, projLastOne_iterUpOp_succ_embedLastZero, map_smul]

/-- Restriction of `iterUpOp (i + 1) k (embedLastOne w)` to the `x_n = 0` block is `0`. -/
@[simp] theorem projLastZero_iterUpOp_embedLastOne (n i k : ℕ) (w : Space (Fin n) i) :
    projLastZero (iterUpOp (i + 1) k (embedLastOne w)) = 0 := by
  induction k with
  | zero => simp [iterUpOp_eq_zero_of_lt (Nat.succ_pos i)]
  | succ k ih =>
    rcases lt_trichotomy k (i + 1) with hlt | rfl | hgt
    · cases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
      | inl heq => obtain rfl : k = i := Nat.succ.inj heq; simp
      | inr hlt' => simp [iterUpOp_eq_zero_of_lt hlt']
    · rw [iterUpOp_succ_of_le le_rfl]; simp
    · rw [iterUpOp_succ_of_le (by omega : i + 1 ≤ k), LinearMap.comp_apply, projLastZero_upOp,
        ih, map_zero]

/-- Restriction of `iterUpOp (i + 1) (k + 1) (embedLastOne w)` to the `x_n = 1` block equals
`iterUpOp i k w`. -/
@[simp] theorem projLastOne_iterUpOp_succ_embedLastOne (n i k : ℕ) (w : Space (Fin n) i) :
    projLastOne (iterUpOp (i + 1) (k + 1) (embedLastOne w)) = iterUpOp i k w := by
  induction k with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      simp [iterUpOp_eq_zero_of_lt (by omega : 1 < i + 2), iterUpOp_eq_zero_of_lt (Nat.succ_pos i)]
  | succ k ih =>
    rcases lt_trichotomy (k + 1) i with hlt | rfl | hgt
    · simp [iterUpOp_eq_zero_of_lt (by omega : k + 2 < i + 1), iterUpOp_eq_zero_of_lt hlt]
    · simp
    · rw [iterUpOp_succ_of_le (by omega : i + 1 ≤ k + 1),
        iterUpOp_succ_of_le (by omega : i ≤ k), LinearMap.comp_apply, LinearMap.comp_apply,
        projLastOne_upOp_succ, projLastZero_iterUpOp_embedLastOne, zero_add, ih]

/-- Full block formula for `iterUpOp (i + 1) (k + 1) (embedLastOne w)`. -/
theorem iterUpOp_succ_embedLastOne (n i k : ℕ) (w : Space (Fin n) i) :
    iterUpOp (i + 1) (k + 1) (embedLastOne w) = embedLastOne (iterUpOp i k w) := by
  rw [eq_embedLastZero_add_embedLastOne (iterUpOp (i + 1) (k + 1) (embedLastOne w)),
    projLastZero_iterUpOp_embedLastOne, projLastOne_iterUpOp_succ_embedLastOne, map_zero, zero_add]

/-- Restriction of `iterDownOp k i (embedLastZero u)` to the `x_n = 0` block equals
`iterDownOp k i u`. -/
@[simp] theorem projLastZero_iterDownOp_embedLastZero (n k i : ℕ) (u : Space (Fin n) k) :
    projLastZero (iterDownOp k i (embedLastZero u)) = iterDownOp k i u := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_projLastZero_eq_inner_embedLastZero, inner_iterDownOp_eq_inner_iterUpOp,
    real_inner_comm, ← inner_projLastZero_eq_inner_embedLastZero,
    projLastZero_iterUpOp_embedLastZero, real_inner_comm, ← inner_iterDownOp_eq_inner_iterUpOp]

/-- Restriction of `iterDownOp (k + 1) i (embedLastOne w)` to the `x_n = 0` block equals
`((k + 1 - i : ℕ) : ℝ) • iterDownOp k i w`. -/
@[simp] theorem projLastZero_iterDownOp_succ_embedLastOne (n k i : ℕ) (w : Space (Fin n) k) :
    projLastZero (iterDownOp (k + 1) i (embedLastOne w)) =
      ((k + 1 - i : ℕ) : ℝ) • iterDownOp k i w := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_projLastZero_eq_inner_embedLastZero, inner_iterDownOp_eq_inner_iterUpOp,
    real_inner_comm, ← inner_projLastOne_eq_inner_embedLastOne,
    projLastOne_iterUpOp_succ_embedLastZero, inner_smul_left, conj_trivial, real_inner_comm,
    ← inner_iterDownOp_eq_inner_iterUpOp, inner_smul_left, conj_trivial]

/-- Restriction of `iterDownOp (k + 1) (i + 1) (embedLastZero u)` to the `x_n = 1` block is `0`. -/
@[simp] theorem projLastOne_iterDownOp_succ_succ_embedLastZero (n k i : ℕ)
    (u : Space (Fin n) (k + 1)) :
    projLastOne (iterDownOp (k + 1) (i + 1) (embedLastZero u)) = 0 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_projLastOne_eq_inner_embedLastOne, inner_iterDownOp_eq_inner_iterUpOp,
    real_inner_comm, ← inner_projLastZero_eq_inner_embedLastZero,
    projLastZero_iterUpOp_embedLastOne, inner_zero_left, inner_zero_left]

/-- Restriction of `iterDownOp (k + 1) (i + 1) (embedLastOne w)` to the `x_n = 1` block equals
`iterDownOp k i w`. -/
@[simp] theorem projLastOne_iterDownOp_succ_succ_embedLastOne (n k i : ℕ) (w : Space (Fin n) k) :
    projLastOne (iterDownOp (k + 1) (i + 1) (embedLastOne w)) = iterDownOp k i w := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_projLastOne_eq_inner_embedLastOne, inner_iterDownOp_eq_inner_iterUpOp,
    real_inner_comm, ← inner_projLastOne_eq_inner_embedLastOne,
    projLastOne_iterUpOp_succ_embedLastOne, real_inner_comm, ← inner_iterDownOp_eq_inner_iterUpOp]

/-- Combined block formula for `projLastZero (iterDownOp (k + 1) i f)`. -/
theorem projLastZero_iterDownOp_succ (n k i : ℕ) (f : Space (Fin (n + 1)) (k + 1)) :
    projLastZero (iterDownOp (k + 1) i f) =
      iterDownOp (k + 1) i (projLastZero f) +
        ((k + 1 - i : ℕ) : ℝ) • iterDownOp k i (projLastOne f) := by
  conv_lhs => rw [eq_embedLastZero_add_embedLastOne f]; simp

/-- Combined block formula for `projLastOne (iterDownOp (k + 1) (i + 1) f)`. -/
theorem projLastOne_iterDownOp_succ_succ (n k i : ℕ) (f : Space (Fin (n + 1)) (k + 1)) :
    projLastOne (iterDownOp (k + 1) (i + 1) f) = iterDownOp k i (projLastOne f) := by
  conv_lhs => rw [eq_embedLastZero_add_embedLastOne f]; simp

end FinBlockDecomposition

end Papers.arxiv_2111_03213
