module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05644.MinorToUSO
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# USO violations to non-positive minors (`arXiv:2110.05644`, Section 4.2)

Formalizes Section 4.2 (`main.tex` lines 1007–1136) of Spencer Gordon and Kevin Shu,
*"On the computational equivalence of co-NP refutations of a matrix being a P-matrix"*
(`arXiv:2110.05644`), together with Formalization Note 4 (counterexample and symmetric-difference
repair of `lem:newsink`) and Formalization Note 5 (Schur complement reduction in Theorem 4).

## Main results

* `complementaryMatrix_inv_mulVec_restrict_superset`,
  `principalMinor_union_eq_mul_schurComplement`,
  `complementaryMatrix_inv_mulVec_schurComplement`: face restriction to `T = α ∪ β` and Schur
  complement quotient on `S = α ∩ β` (`main.tex` L1016–1055).
* `lem_newsink_literal_counterexample`, `lem_newsink_repaired`: Formalization Note 4
  counterexample to the literal `β + i` claim of Lemma 10 (`lem:newsink`, L1092–1136) and its
  sharp symmetric-difference repair (`β ∆ {k}` for `k ∈ α ∆ β`).
* `exists_pv1_of_two_sinks`: Lemma 9 (`main.tex` L1083–1102).
* `exists_pv1_of_pv3`, `IsPMatrix.not_exists_pv3`, `isPMatrix_iff_not_exists_pv3`: Theorem 4
  (`(PV3) → (PV1)`, `main.tex` L1008–1082) and full equivalence over `ℚ`.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix

section FaceRestrictionAndSchurComplement

variable {n : ℕ} {K : Type*} [Field K]

/-- **Theorem 4, Step 1 (`main.tex` L1016–1018)**: restricting `M` and `q` to any superset
`T ⊇ α` preserves the exact vector `(𝒞(α, M)⁻¹ *ᵥ q)|_T`. -/
theorem complementaryMatrix_inv_mulVec_restrict_superset (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) {α T : Finset (Fin n)} (hαT : α ⊆ T)
    (hCα : (complementaryMatrix α M).det ≠ 0) :
    let e : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    let MT : Matrix (Fin T.card) (Fin T.card) K := (principalSubmatrix M T).submatrix e.symm e.symm
    let qT : Fin T.card → K := fun j ↦ q (e.symm j).1
    let αT : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (e.symm j).1 ∈ α
    (complementaryMatrix αT MT).det ≠ 0 ∧
      ∀ i : Fin T.card,
        ((complementaryMatrix αT MT)⁻¹ *ᵥ qT) i =
          ((complementaryMatrix α M)⁻¹ *ᵥ q) (e.symm i).1 := by
  intro e MT qT αT
  have hminor : MT.principalMinor αT = M.principalMinor α := by
    let emb : Fin T.card ↪ Fin n :=
      ⟨fun j ↦ (e.symm j).1, fun a b h ↦ e.symm.injective (Subtype.ext h)⟩
    have hMT : MT = M.submatrix emb emb := rfl
    rw [hMT, Matrix.principalMinor_submatrix]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, αT, emb]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx
      refine ⟨e ⟨x, hαT hx⟩, ?_, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using hx
      · exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hαT hx⟩)
  have hCαT : (complementaryMatrix αT MT).det ≠ 0 := by
    rw [det_complementaryMatrix, hminor]
    have hMα : M.principalMinor α ≠ 0 := by
      intro h0
      rw [det_complementaryMatrix, h0, mul_zero] at hCα
      exact hCα rfl
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hMα
  refine ⟨hCαT, ?_⟩
  set v := (complementaryMatrix α M)⁻¹ *ᵥ q
  have hCv : complementaryMatrix α M *ᵥ v = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hCα),
      Matrix.one_mulVec]
  let vT : Fin T.card → K := fun j ↦ v (e.symm j).1
  have hCvT : complementaryMatrix αT MT *ᵥ vT = qT := by
    ext i
    have hi := congrFun hCv (e.symm i).1
    simp only [qT]
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, complementaryMatrix_apply, MT,
      principalSubmatrix_apply, Matrix.submatrix_apply, vT]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hjT ↦ by
      have hjα : j ∉ α := fun h ↦ hjT (hαT h)
      have hne : (e.symm i).1 ≠ j := fun h ↦ hjT (h ▸ (e.symm i).2)
      simp [hjα, hne])]
    rw [← Finset.sum_coe_sort T]
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    have hmem : j ∈ αT ↔ (e.symm j).1 ∈ α := by simp [αT]
    have heq : i = j ↔ (e.symm i).1 = (e.symm j).1 :=
      ⟨fun h ↦ by rw [h], fun h ↦ e.symm.injective (Subtype.ext h)⟩
    by_cases hj : j ∈ αT
    · have hj' : (e.symm j).1 ∈ α := hmem.mp hj
      simp [hj, hj']
    · have hj' : (e.symm j).1 ∉ α := fun h ↦ hj (hmem.mpr h)
      by_cases hij : i = j
      · subst hij; simp [hj, hj']
      · have hij' : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦ hij (heq.mpr h)
        simp [hj, hj', hij, hij']
  have hvT_eq : (complementaryMatrix αT MT)⁻¹ *ᵥ qT = vT := by
    rw [← hCvT, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCαT),
      Matrix.one_mulVec]
  intro i
  exact congrFun hvT_eq i

/-- **Theorem 4, Step 2a (Schur complement minor identity, `main.tex` L1033–1044)**:
for any `S ⊆ [n]` with `det(M|_S) ≠ 0` and any `γ ⊆ Sᶜ`,
`det(M|_{S ∪ γ}) = det(M|_S) * det((M / M|_S)|_γ)`. -/
theorem principalMinor_union_eq_mul_schurComplement (M : Matrix (Fin n) (Fin n) K)
    {S : Finset (Fin n)} (hS : M.principalMinor S ≠ 0) (γ : Finset ↥Sᶜ) :
    let emb : ↥Sᶜ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    M.principalMinor (S ∪ γ.map emb) =
      M.principalMinor S * (principalSchurComplement M S).principalMinor γ := by
  intro emb
  let e : ↥S ⊕ ↥γ ≃ ↥(S ∪ γ.map emb) :=
    { toFun := Sum.elim
        (fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩)
        (fun y ↦ ⟨y.1.1, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)⟩)
      invFun := fun z ↦
        if hz : z.1 ∈ S then Sum.inl ⟨z.1, hz⟩
        else Sum.inr ⟨⟨z.1, Finset.mem_compl.mpr hz⟩, by
          rcases Finset.mem_union.mp z.2 with h1 | h2
          · exact absurd h1 hz
          · rw [Finset.mem_map] at h2
            obtain ⟨y, hy, hyz⟩ := h2
            have : y = ⟨z.1, Finset.mem_compl.mpr hz⟩ := Subtype.ext hyz
            exact this ▸ hy⟩
      left_inv := by
        rintro (x | y)
        · simp [x.2]
        · have hy : y.1.1 ∉ S := Finset.mem_compl.mp y.1.2
          simp [hy]
      right_inv := fun z ↦ by
        by_cases hz : z.1 ∈ S <;> simp [hz] }
  let A : Matrix ↥S ↥S K := principalSubmatrix M S
  let B : Matrix ↥S ↥γ K := M.submatrix (Subtype.val : ↥S → Fin n) (fun y : ↥γ ↦ y.1.1)
  let C : Matrix ↥γ ↥S K := M.submatrix (fun y : ↥γ ↦ y.1.1) (Subtype.val : ↥S → Fin n)
  let E : Matrix ↥γ ↥γ K := M.submatrix (fun y : ↥γ ↦ y.1.1) (fun y : ↥γ ↦ y.1.1)
  have hblock : (M.submatrix (Subtype.val : ↥(S ∪ γ.map emb) → Fin n) Subtype.val).submatrix e e =
      Matrix.fromBlocks A B C E := by
    ext (r | r) (c | c) <;> rfl
  have hAdet : A.det ≠ 0 := by rwa [det_principalSubmatrix]
  have : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hAdet)
  have hinvA : ⅟A = A⁻¹ := by rw [Matrix.invOf_eq_nonsing_inv]
  have hschur_eq : E - C * A⁻¹ * B =
      (principalSchurComplement M S).submatrix (Subtype.val : ↥γ → ↥Sᶜ) Subtype.val := by
    ext r c
    rfl
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def, Matrix.principalMinor_def]
  rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks₁₁, hinvA, hschur_eq]
  rfl

/-- **Theorem 4, Step 2b (Schur complement outmap identity, `main.tex` L1043–1055)**:
for `S ⊆ α` with `det(M|_S) ≠ 0` and `det(𝒞(α, M)) ≠ 0`, the Schur complement
`M' = principalSchurComplement M S` and `q' = schurVec M S q` satisfy
`(𝒞(α', M')⁻¹ *ᵥ q')_i = (𝒞(α, M)⁻¹ *ᵥ q)_i` for all `i ∈ Sᶜ`. -/
theorem complementaryMatrix_inv_mulVec_schurComplement (M : Matrix (Fin n) (Fin n) K)
    (q : Fin n → K) {S α : Finset (Fin n)} (hSα : S ⊆ α)
    (hS : M.principalMinor S ≠ 0) (hCα : (complementaryMatrix α M).det ≠ 0) :
    let e : ↥Sᶜ ≃ Fin Sᶜ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)
    let M' : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) K :=
      (principalSchurComplement M S).submatrix e.symm e.symm
    let q' : Fin Sᶜ.card → K := fun j ↦ schurVec M S q (e.symm j)
    let α' : Finset (Fin Sᶜ.card) := Finset.univ.filter fun j ↦ (e.symm j).1 ∈ α
    (complementaryMatrix α' M').det ≠ 0 ∧
      ∀ i : Fin Sᶜ.card,
        ((complementaryMatrix α' M')⁻¹ *ᵥ q') i =
          ((complementaryMatrix α M)⁻¹ *ᵥ q) (e.symm i).1 := by
  intro e M' q' α'
  let γ : Finset ↥Sᶜ := Finset.univ.filter fun x : ↥Sᶜ ↦ x.1 ∈ α
  let emb : ↥Sᶜ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hunion : S ∪ γ.map emb = α := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      γ, emb]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact hSα hx
      · exact hy
    · intro hx
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨⟨x, Finset.mem_compl.mpr hxS⟩, hx, rfl⟩
  have hminor_eq : M'.principalMinor α' = (principalSchurComplement M S).principalMinor γ := by
    rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
    let f : ↥α' ≃ ↥γ :=
      { toFun := fun x ↦ ⟨e.symm x.1, by
          simp only [γ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y ↦ ⟨e y.1, by
          simp only [α', Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp y.2).2⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
    have hmat : M'.submatrix (Subtype.val : ↥α' → Fin Sᶜ.card) Subtype.val =
        ((principalSchurComplement M S).submatrix (Subtype.val : ↥γ → ↥Sᶜ) Subtype.val).submatrix
          f f := by
      ext r c; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self]
  have hMα_ne : M.principalMinor α ≠ 0 := by
    intro h0
    rw [det_complementaryMatrix, h0, mul_zero] at hCα
    exact hCα rfl
  have hM'α'_ne : M'.principalMinor α' ≠ 0 := by
    have hmul := principalMinor_union_eq_mul_schurComplement M hS γ
    dsimp only at hmul
    rw [hunion] at hmul
    rw [hminor_eq]
    intro h0
    rw [h0, mul_zero] at hmul
    exact hMα_ne hmul
  have hCα' : (complementaryMatrix α' M').det ≠ 0 := by
    rw [det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM'α'_ne
  refine ⟨hCα', ?_⟩
  set v := (complementaryMatrix α M)⁻¹ *ᵥ q
  have hCv : complementaryMatrix α M *ᵥ v = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hCα),
      Matrix.one_mulVec]
  let A : Matrix ↥S ↥S K := principalSubmatrix M S
  let B : Matrix ↥S ↥Sᶜ K := M.submatrix (Subtype.val : ↥S → Fin n) (Subtype.val : ↥Sᶜ → Fin n)
  let C : Matrix ↥Sᶜ ↥S K := M.submatrix (Subtype.val : ↥Sᶜ → Fin n) (Subtype.val : ↥S → Fin n)
  let E : Matrix ↥Sᶜ ↥Sᶜ K := principalSubmatrix M Sᶜ
  let vS : ↥S → K := fun j ↦ v j.1
  let vSc : ↥Sᶜ → K := fun j ↦ v j.1
  let vScα : ↥Sᶜ → K := fun j ↦ if j.1 ∈ α then v j.1 else 0
  let qS : ↥S → K := fun j ↦ q j.1
  let qSc : ↥Sᶜ → K := fun j ↦ q j.1
  have hsum_split : ∀ g : Fin n → K,
      ∑ j : Fin n, g j = (∑ j : ↥S, g j.1) + ∑ j : ↥Sᶜ, g j.1 := by
    intro g
    rw [← Finset.sum_add_sum_compl S g]
    congr 1
    · exact (Finset.sum_coe_sort S g).symm
    · exact (Finset.sum_coe_sort Sᶜ g).symm
  have hrowS : -(A *ᵥ vS) - B *ᵥ vScα = qS := by
    ext i
    have hi := congrFun hCv i.1
    dsimp only [qS]
    rw [← hi]
    simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, complementaryMatrix_apply,
      A, B, principalSubmatrix_apply, Matrix.submatrix_apply, vS, vScα]
    rw [hsum_split]
    have h1 : ∑ j : ↥S, (if j.1 ∈ α then -M i.1 j.1 else if i.1 = j.1 then 1 else 0) * v j.1 =
        -(∑ j : ↥S, M i.1 j.1 * v j.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hSα j.2]
    have h2 : ∑ j : ↥Sᶜ, (if j.1 ∈ α then -M i.1 j.1 else if i.1 = j.1 then 1 else 0) * v j.1 =
        -(∑ j : ↥Sᶜ, M i.1 j.1 * (if j.1 ∈ α then v j.1 else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_compl.mp j.2) (h ▸ i.2)
      by_cases hjα : j.1 ∈ α <;> simp [hjα, hne]
    rw [h1, h2, sub_eq_add_neg]
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rwa [det_principalSubmatrix])
  have hvS_eq : vS = -(A⁻¹ *ᵥ qS) - A⁻¹ *ᵥ (B *ᵥ vScα) := by
    have h1 : A *ᵥ vS = -qS - B *ᵥ vScα := by
      ext i
      have h := congrFun hrowS i
      simp only [Pi.sub_apply, Pi.neg_apply] at h ⊢
      rw [← h]
      ring
    calc
      vS = (A⁻¹ * A) *ᵥ vS := by rw [Matrix.nonsing_inv_mul _ hAunit, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ vS) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = A⁻¹ *ᵥ (-qS - B *ᵥ vScα) := by rw [h1]
      _ = -(A⁻¹ *ᵥ qS) - A⁻¹ *ᵥ (B *ᵥ vScα) := by rw [Matrix.mulVec_sub, Matrix.mulVec_neg]
  have hrowSc : -(C *ᵥ vS) - E *ᵥ vScα + (vSc - vScα) = qSc := by
    ext i
    have hi := congrFun hCv i.1
    dsimp only [qSc]
    rw [← hi]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
      complementaryMatrix_apply, C, E, principalSubmatrix_apply, Matrix.submatrix_apply,
      vS, vSc, vScα]
    rw [hsum_split]
    have h1 : ∑ j : ↥S, (if j.1 ∈ α then -M i.1 j.1 else if i.1 = j.1 then 1 else 0) * v j.1 =
        -(∑ j : ↥S, M i.1 j.1 * v j.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hSα j.2]
    have h2 : ∑ j : ↥Sᶜ, (if j.1 ∈ α then -M i.1 j.1 else if i.1 = j.1 then 1 else 0) * v j.1 =
        -(∑ j : ↥Sᶜ, M i.1 j.1 * (if j.1 ∈ α then v j.1 else 0)) +
          (v i.1 - if i.1 ∈ α then v i.1 else 0) := by
      have hsplit2 : ∑ j : ↥Sᶜ,
          (if j.1 ∈ α then -M i.1 j.1 else if i.1 = j.1 then 1 else 0) * v j.1 =
          (∑ j : ↥Sᶜ, -(M i.1 j.1 * (if j.1 ∈ α then v j.1 else 0))) +
            ∑ j : ↥Sᶜ, if j.1 ∉ α then (if i.1 = j.1 then 1 else 0) * v j.1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjα : j.1 ∈ α <;> simp [hjα]
      rw [hsplit2, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · by_cases hiα : i.1 ∈ α <;> simp [hiα]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2]
    ring
  let v' : Fin Sᶜ.card → K := fun j ↦ v (e.symm j).1
  have hCv' : complementaryMatrix α' M' *ᵥ v' = q' := by
    ext i
    have hsc := congrFun hrowSc (e.symm i)
    rw [hvS_eq, Matrix.mulVec_sub, Matrix.mulVec_neg] at hsc
    have hq'_i : q' i = qSc (e.symm i) - (C *ᵥ (A⁻¹ *ᵥ qS)) (e.symm i) := rfl
    rw [hq'_i]
    have hschur_lhs : (complementaryMatrix α' M' *ᵥ v') i =
        -((principalSchurComplement M S *ᵥ vScα) (e.symm i)) + (vSc - vScα) (e.symm i) := by
      simp only [Matrix.mulVec, dotProduct, complementaryMatrix_apply, M',
        Matrix.submatrix_apply, v', Pi.sub_apply, vSc, vScα]
      have hsum_eq : ∑ j : Fin Sᶜ.card,
          (if j ∈ α' then -principalSchurComplement M S (e.symm i) (e.symm j)
            else if i = j then 1 else 0) * v (e.symm j).1 =
          ∑ x : ↥Sᶜ,
          (if x.1 ∈ α then -principalSchurComplement M S (e.symm i) x
            else if i = e x then 1 else 0) * v x.1 := by
        refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
        have hmem : j ∈ α' ↔ (e.symm j).1 ∈ α := by simp [α']
        simp [hmem]
      rw [hsum_eq]
      have hterm : ∑ x : ↥Sᶜ,
          (if x.1 ∈ α then -principalSchurComplement M S (e.symm i) x
            else if i = e x then 1 else 0) * v x.1 =
          (∑ x : ↥Sᶜ, -(principalSchurComplement M S (e.symm i) x *
            if x.1 ∈ α then v x.1 else 0)) +
          ∑ x : ↥Sᶜ, if x.1 ∉ α then (if i = e x then 1 else 0) * v x.1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxα : x.1 ∈ α <;> simp [hxα]
      rw [hterm, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_eq_single (e.symm i)]
      · by_cases hiα : (e.symm i).1 ∈ α <;> simp [hiα]
      · intro x _ hxi
        have hne : i ≠ e x := fun h ↦ hxi (by simpa using congrArg e.symm h.symm)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hschur_lhs]
    have hschur_mul : (principalSchurComplement M S *ᵥ vScα) (e.symm i) =
        (E *ᵥ vScα) (e.symm i) - (C *ᵥ (A⁻¹ *ᵥ (B *ᵥ vScα))) (e.symm i) := by
      have hdef : principalSchurComplement M S = E - C * A⁻¹ * B := rfl
      rw [hdef, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rfl
    rw [hschur_mul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hsc ⊢
    rw [← hsc]
    ring
  have hv'_eq : (complementaryMatrix α' M')⁻¹ *ᵥ q' = v' := by
    rw [← hCv', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCα'),
      Matrix.one_mulVec]
  intro i
  exact congrFun hv'_eq i

end FaceRestrictionAndSchurComplement

section TwoSinksAndPV3ToPV1

/-- **Formalization Note 4 counterexample (`lem:newsink`, `main.tex` L1092–1136)**: for the
`3 × 3` integer matrix `M = [[1, 0, 2], [-1, 1, -3], [-2, 2, -3]]`, `α = {0}`, `β = {1, 2}`,
and `q = (-1, 6, 3)`:
all hypotheses of Lemma 10 hold (`α` and `β` are sinks for `q`, `α \ β = {0} ≠ ∅`,
`det(M|_α) = 1 > 0`, `det(M|_β) = 3 > 0`, `det(M|_{β + 0}) = 3 > 0`), yet there is NO vector
`q' ∈ ℝ³` for which both `α` and `β + 0 = {0, 1, 2}` are sinks. -/
theorem lem_newsink_literal_counterexample :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 2], ![-1, 1, -3], ![-2, 2, -3]]
    let α : Finset (Fin 3) := {0}
    let β : Finset (Fin 3) := {1, 2}
    let q : Fin 3 → ℝ := ![-1, 6, 3]
    IsSink M q α ∧ IsSink M q β ∧
      0 < M.principalMinor α ∧ 0 < M.principalMinor β ∧
      (∀ i ∈ α \ β, 0 < M.principalMinor (insert i β)) ∧
      ¬ ∃ q' : Fin 3 → ℝ, IsSink M q' α ∧ IsSink M q' (insert 0 β) := by
  intro M α β q
  have hCα_det : (complementaryMatrix α M).det = -1 := by
    rw [Matrix.det_fin_three]
    norm_num [M, α, complementaryMatrix_apply]
  have hCβ_det : (complementaryMatrix β M).det = 3 := by
    rw [Matrix.det_fin_three]
    norm_num [M, β, complementaryMatrix_apply]
  have hC0β_det : (complementaryMatrix (insert 0 β) M).det = -3 := by
    rw [Matrix.det_fin_three]
    norm_num [M, β, complementaryMatrix_apply]
  have hMα : M.principalMinor α = 1 := by
    have h := det_complementaryMatrix α M
    rw [hCα_det] at h
    have hcard : α.card = 1 := by decide
    rw [hcard] at h
    linarith
  have hMβ : M.principalMinor β = 3 := by
    have h := det_complementaryMatrix β M
    rw [hCβ_det] at h
    have hcard : β.card = 2 := by decide
    rw [hcard] at h
    linarith
  have hM0β : M.principalMinor (insert 0 β) = 3 := by
    have h := det_complementaryMatrix (insert 0 β) M
    rw [hC0β_det] at h
    have hcard : (insert 0 β).card = 3 := by decide
    rw [hcard] at h
    linarith
  have hsinkα : IsSink M q α := by
    refine ⟨by rw [hCα_det]; norm_num, ?_⟩
    have hmul : complementaryMatrix α M *ᵥ (![1, 5, 1] : Fin 3 → ℝ) = q := by
      ext i
      fin_cases i <;> simp [complementaryMatrix_apply, M, α, q, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> norm_num
    have hinv : (complementaryMatrix α M)⁻¹ *ᵥ q = ![1, 5, 1] := by
      rw [← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hCα_det]; norm_num)),
        Matrix.one_mulVec]
    rw [hinv]
    intro i; fin_cases i <;> norm_num
  have hsinkβ : IsSink M q β := by
    refine ⟨by rw [hCβ_det]; norm_num, ?_⟩
    have hmul : complementaryMatrix β M *ᵥ (![5, 3, 3] : Fin 3 → ℝ) = q := by
      ext i
      fin_cases i <;> simp [complementaryMatrix_apply, M, β, q, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> norm_num
    have hinv : (complementaryMatrix β M)⁻¹ *ᵥ q = ![5, 3, 3] := by
      rw [← hmul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hCβ_det]; norm_num)),
        Matrix.one_mulVec]
    rw [hinv]
    intro i; fin_cases i <;> norm_num
  refine ⟨hsinkα, hsinkβ, by linarith, by linarith, ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := by
      have hdiff : α \ β = {0} := by decide
      rw [hdiff, Finset.mem_singleton] at hi
      exact hi
    subst hi0
    linarith
  · rintro ⟨q', hα', h0β'⟩
    set x := (complementaryMatrix α M)⁻¹ *ᵥ q'
    set y := (complementaryMatrix (insert 0 β) M)⁻¹ *ᵥ q'
    have hCx : complementaryMatrix α M *ᵥ x = q' := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hα'.1),
        Matrix.one_mulVec]
    have hCy : complementaryMatrix (insert 0 β) M *ᵥ y = q' := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h0β'.1),
        Matrix.one_mulVec]
    have h0 := congrFun (hCx.trans hCy.symm) 0
    have h2 := congrFun (hCx.trans hCy.symm) 2
    simp only [complementaryMatrix_apply, M, α, β, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_three] at h0 h2
    norm_num at h0 h2
    have hx2 : 0 < x 2 := hα'.2 2
    have hy1 : 0 < y 1 := h0β'.2 1
    have hy2 : 0 < y 2 := h0β'.2 2
    linarith

section RepairedNewSinkAndPV3ToPV1

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Sharp repair of Lemma 10 (`lem:newsink`, `main.tex` L1092–1136)**: given distinct sinks
`α ≠ β` for `(M, q)` such that `det(M|_β) > 0` and `det(M|_{β ∆ {k}}) > 0` for all `k ∈ α ∆ β`,
there exist `k ∈ α ∆ β` and a vector `q'` such that BOTH `α` and `β ∆ {k}` are sinks for
`(M, q')` (reducing `|α ∆ β|` by `1`). -/
theorem lem_newsink_repaired {M : Matrix (Fin n) (Fin n) K} {q : Fin n → K}
    {α β : Finset (Fin n)} (hne : α ≠ β) (hα : IsSink M q α) (hβ : IsSink M q β)
    (hdetβ : 0 < M.principalMinor β)
    (hdetAdj : ∀ k ∈ symmDiff α β, 0 < M.principalMinor (symmDiff β {k})) :
    ∃ k ∈ symmDiff α β, ∃ q' : Fin n → K,
      IsSink M q' α ∧ IsSink M q' (symmDiff β {k}) ∧
        (symmDiff α (symmDiff β {k})).card < (symmDiff α β).card := by
  classical
  have hsd_ne : (symmDiff α β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hne (symmDiff_eq_bot.mp h)
  obtain ⟨i₀, hi₀⟩ := hsd_ne
  let v₀ : Fin n → K := complementaryMatrix α M *ᵥ Pi.single i₀ 1
  have hα_v₀ : (complementaryMatrix α M)⁻¹ *ᵥ v₀ = Pi.single i₀ 1 := by
    dsimp only [v₀]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hα.1),
      Matrix.one_mulVec]
  have hβ_v₀_neg : ((complementaryMatrix β M)⁻¹ *ᵥ v₀) i₀ < 0 := by
    rw [inv_mulVec_apply_eq_det_updateCol_div hβ.1]
    have hupd : (complementaryMatrix β M).updateCol i₀ v₀ =
        complementaryMatrix (symmDiff β {i₀}) M := by
      ext r c
      by_cases hci : c = i₀
      · subst hci
        have hmem_iff : c ∈ symmDiff β {c} ↔ c ∈ α := by
          have hc_sd : c ∈ symmDiff α β := hi₀
          simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hc_sd ⊢
          tauto
        simp [v₀, complementaryMatrix_apply, hmem_iff]
      · have hmem_iff : c ∈ symmDiff β {i₀} ↔ c ∈ β := by simp [Finset.mem_symmDiff, hci]
        simp [hci, complementaryMatrix_apply, hmem_iff]
    rw [hupd, det_complementaryMatrix, det_complementaryMatrix,
      neg_one_pow_card_symmDiff_singleton]
    have hpow : (-1 : K) ^ β.card ≠ 0 := pow_ne_zero _ (by norm_num)
    have hdiv : (-((-1 : K) ^ β.card) * M.principalMinor (symmDiff β {i₀})) /
        ((-1 : K) ^ β.card * M.principalMinor β) =
        -(M.principalMinor (symmDiff β {i₀}) / M.principalMinor β) := by
      field_simp [hpow, ne_of_gt hdetβ]
    rw [hdiv]
    exact neg_lt_zero.mpr (div_pos (hdetAdj i₀ hi₀) hdetβ)
  let eCompl : Fin n → K := fun j ↦ if j ∈ symmDiff α β then 0 else 1
  let a : Fin n → K := complementaryMatrix β M *ᵥ eCompl
  have hα_a : (complementaryMatrix α M)⁻¹ *ᵥ a = eCompl := by
    have ha_eq : a = complementaryMatrix α M *ᵥ eCompl := by
      ext r
      simp only [a, Matrix.mulVec, dotProduct, eCompl]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ symmDiff α β
      · simp [hj]
      · have hiff : j ∈ α ↔ j ∈ β := by
          simp only [Finset.mem_symmDiff, not_or, not_and, not_not] at hj
          exact ⟨hj.1, hj.2⟩
        simp [complementaryMatrix_apply, hiff]
    rw [ha_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hα.1),
      Matrix.one_mulVec]
  have hβ_a : (complementaryMatrix β M)⁻¹ *ᵥ a = eCompl := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hβ.1),
      Matrix.one_mulVec]
  let w₀ : Fin n → K := (complementaryMatrix β M)⁻¹ *ᵥ v₀
  let Kval : K := 1 + ∑ j : Fin n, |w₀ j|
  have hKval_pos : 0 < Kval := by
    have hsum : 0 ≤ ∑ j : Fin n, |w₀ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let v : Fin n → K := v₀ + Kval • a
  have hα_v : ∀ j, 0 ≤ ((complementaryMatrix α M)⁻¹ *ᵥ v) j := by
    intro j
    have h1 : (complementaryMatrix α M)⁻¹ *ᵥ v = Pi.single i₀ 1 + Kval • eCompl := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, hα_v₀, hα_a]
    rw [h1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eCompl]
    have h1' : (0 : K) ≤ if j = i₀ then 1 else 0 := by split_ifs <;> norm_num
    have h2' : (0 : K) ≤ Kval * (if j ∈ symmDiff α β then 0 else 1) := by
      split_ifs <;> linarith
    linarith
  let w : Fin n → K := (complementaryMatrix β M)⁻¹ *ᵥ v
  have hw_eq : w = w₀ + Kval • eCompl := by
    simp only [w, w₀, v, Matrix.mulVec_add, Matrix.mulVec_smul, hβ_a]
  have hw_pos_out : ∀ j, j ∉ symmDiff α β → 0 < w j := by
    intro j hj
    rw [hw_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eCompl, hj, ↓reduceIte, mul_one]
    have hle : |w₀ j| ≤ ∑ r : Fin n, |w₀ r| :=
      Finset.single_le_sum (fun r _ ↦ abs_nonneg (w₀ r)) (Finset.mem_univ j)
    have hneg : -|w₀ j| ≤ w₀ j := neg_abs_le (w₀ j)
    linarith
  have hw_i₀ : w i₀ < 0 := by
    rw [hw_eq]
    simpa [eCompl, hi₀] using hβ_v₀_neg
  let u : Fin n → K := (complementaryMatrix β M)⁻¹ *ᵥ q
  let negSet : Finset (Fin n) := Finset.univ.filter fun j ↦ w j < 0
  have hneg_ne : negSet.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_i₀⟩⟩
  obtain ⟨k, hk_mem, hk_min⟩ :=
    negSet.exists_min_image (fun j ↦ u j / (-w j)) hneg_ne
  have hwk_neg : w k < 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_sd : k ∈ symmDiff α β := by
    by_contra hnot
    linarith [hw_pos_out k hnot]
  let t : K := u k / (-w k)
  have ht_pos : 0 < t := div_pos (hβ.2 k) (neg_pos.mpr hwk_neg)
  let q₁ : Fin n → K := q + t • v
  have hα_q₁ : ∀ j, 0 < ((complementaryMatrix α M)⁻¹ *ᵥ q₁) j := by
    intro j
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hα.2 j
    have h2 := mul_nonneg ht_pos.le (hα_v j)
    linarith
  let w' : Fin n → K := (complementaryMatrix β M)⁻¹ *ᵥ q₁
  have hw'_eq : w' = u + t • w := by
    simp only [w', u, w, q₁, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hw'_nonneg : ∀ j, 0 ≤ w' j := by
    intro j
    rw [hw'_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwj : w j < 0
    · have hle : t ≤ u j / (-w j) :=
        hk_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩)
      have hmul : t * (-w j) ≤ u j := (le_div_iff₀ (neg_pos.mpr hwj)).mp hle
      linarith
    · have hmul : 0 ≤ t * w j := mul_nonneg ht_pos.le (not_lt.mp hwj)
      linarith [hβ.2 j]
  have hw'_k : w' k = 0 := by
    rw [hw'_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
    have hne0 : -w k ≠ 0 := ne_of_gt (neg_pos.mpr hwk_neg)
    have hcancel : u k / (-w k) * w k = -u k := by
      calc
        u k / (-w k) * w k = -(u k / (-w k) * (-w k)) := by ring
        _ = -u k := by rw [div_mul_cancel₀ _ hne0]
    linarith
  set β' := symmDiff β {k}
  have hCβ' : (complementaryMatrix β' M).det ≠ 0 := by
    rw [det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (hdetAdj k hk_sd))
  have hβ'_q₁ : (complementaryMatrix β' M)⁻¹ *ᵥ q₁ = w' := by
    have h1 : complementaryMatrix β' M *ᵥ w' = q₁ := by
      rw [complementaryMatrix_symmDiff_singleton_mulVec_of_zero β M k hw'_k]
      dsimp only [w']
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hβ.1),
        Matrix.one_mulVec]
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCβ'),
      Matrix.one_mulVec]
  let ones : Fin n → K := fun _ ↦ 1
  let s : Fin n → K := complementaryMatrix β' M *ᵥ ones
  have hβ'_s : (complementaryMatrix β' M)⁻¹ *ᵥ s = ones := by
    dsimp only [s]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hCβ'),
      Matrix.one_mulVec]
  let uα : Fin n → K := (complementaryMatrix α M)⁻¹ *ᵥ q₁
  let zα : Fin n → K := (complementaryMatrix α M)⁻¹ *ᵥ s
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let umin : K := (Finset.univ.image uα).min' (hfin_ne.image _)
  have humin_pos : 0 < umin := by
    have hmem := Finset.min'_mem (Finset.univ.image uα) (hfin_ne.image _)
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    dsimp only [umin]
    rw [← hj]
    exact hα_q₁ j
  have humin_le : ∀ j, umin ≤ uα j := fun j ↦
    Finset.min'_le (Finset.univ.image uα) (uα j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let zsum : K := 1 + ∑ j : Fin n, |zα j|
  have hzsum_pos : 0 < zsum := by
    have h0 : 0 ≤ ∑ j : Fin n, |zα j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let eps : K := umin / (2 * zsum)
  have heps_pos : 0 < eps := div_pos humin_pos (by linarith)
  let q' : Fin n → K := q₁ + eps • s
  refine ⟨k, hk_sd, q', ⟨hα.1, ?_⟩, ⟨hCβ', ?_⟩, ?_⟩
  · intro j
    have h1 : ((complementaryMatrix α M)⁻¹ *ᵥ q') j = uα j + eps * zα j := by
      simp only [q', uα, zα, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [h1]
    have hzj_le : |zα j| ≤ zsum := by
      have hle : |zα j| ≤ ∑ r : Fin n, |zα r| :=
        Finset.single_le_sum (fun r _ ↦ abs_nonneg (zα r)) (Finset.mem_univ j)
      linarith
    have habs_mul : eps * |zα j| ≤ umin / 2 := by
      calc
        eps * |zα j| ≤ eps * zsum := mul_le_mul_of_nonneg_left hzj_le heps_pos.le
        _ = umin / 2 := by
          dsimp only [eps]
          field_simp [ne_of_gt hzsum_pos]
    have hneg : -|zα j| ≤ zα j := neg_abs_le (zα j)
    have hlow : -(eps * |zα j|) ≤ eps * zα j := by
      have := mul_le_mul_of_nonneg_left hneg heps_pos.le
      linarith
    linarith [humin_le j]
  · intro j
    have h1 : ((complementaryMatrix β' M)⁻¹ *ᵥ q') j = w' j + eps := by
      simp only [q', Matrix.mulVec_add, Matrix.mulVec_smul, hβ'_q₁, hβ'_s, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ones, mul_one]
    rw [h1]
    linarith [hw'_nonneg j]
  · have hsd_eq : symmDiff α β' = (symmDiff α β).erase k := by
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [β', Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and, iff_false]
        simp only [Finset.mem_symmDiff] at hk_sd
        tauto
      · simp [β', Finset.mem_symmDiff, hjk]
    rw [hsd_eq]
    exact Finset.card_erase_lt_of_mem hk_sd

/-- **Lemma 9 (`main.tex` L1083–1102)**: given `M`, `q`, and two distinct sinks `α ≠ β` with
respect to `(M, q)`, there exists a subset `γ ⊆ [n]` with `det(M|_γ) ≤ 0`. -/
theorem exists_pv1_of_two_sinks (M : Matrix (Fin n) (Fin n) K) :
    ∀ (d : ℕ) (q : Fin n → K) (α β : Finset (Fin n)),
      (symmDiff α β).card = d → α ≠ β → IsSink M q α → IsSink M q β →
        ∃ γ : Finset (Fin n), IsPV1 M γ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q α β hcard hne hα hβ
    by_cases hcard1 : (symmDiff α β).card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
      have hβeq : β = symmDiff α {i} := by
        ext j
        have hj : j ∈ symmDiff α β ↔ j = i := by rw [hi, Finset.mem_singleton]
        simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj ⊢
        tauto
      rcases adjacent_sinks_nonpos_minor hα (hβeq ▸ hβ) with h1 | h2
      · exact ⟨α, h1⟩
      · exact ⟨symmDiff α {i}, h2⟩
    · by_cases hMα : M.principalMinor α ≤ 0
      · exact ⟨α, hMα⟩
      · by_cases hMβ : M.principalMinor β ≤ 0
        · exact ⟨β, hMβ⟩
        · by_cases hAdj : ∃ k ∈ symmDiff α β, M.principalMinor (symmDiff β {k}) ≤ 0
          · obtain ⟨k, _, hk⟩ := hAdj
            exact ⟨symmDiff β {k}, hk⟩
          · push Not at hMα hMβ hAdj
            obtain ⟨k, hk_sd, q', hα', hβ', hlt⟩ :=
              lem_newsink_repaired hne hα hβ hMβ hAdj
            have hne' : α ≠ symmDiff β {k} := by
              intro heq
              have hsd_eq : symmDiff α β = {k} := by
                ext j
                rw [heq]
                by_cases hjk : j = k <;> simp [hjk]
              exact hcard1 (by rw [hsd_eq, Finset.card_singleton])
            exact ih (symmDiff α (symmDiff β {k})).card (hcard ▸ hlt) q' α (symmDiff β {k})
              rfl hne' hα' hβ'

/-- **Theorem 4 (`(PV3) → (PV1)`, `main.tex` L1008–1082)**: given any `(PV3)` witness for `M`,
produces a `(PV1)` non-positive principal minor `γ`. -/
theorem exists_pv1_of_pv3 (M : Matrix (Fin n) (Fin n) K)
    {w : Finset (Fin n) ⊕ ((Fin n → K) × Finset (Fin n) × Finset (Fin n))}
    (hw : IsPV3 M w) :
    ∃ γ : Finset (Fin n), IsPV1 M γ := by
  cases w with
  | inl α =>
    refine ⟨α, ?_⟩
    rw [isPV3_inl_iff, det_complementaryMatrix] at hw
    have hpow : (-1 : K) ^ α.card ≠ 0 := pow_ne_zero _ (by norm_num)
    have h0 : M.principalMinor α = 0 := (mul_eq_zero.mp hw).resolve_left hpow
    rw [isPV1_iff, h0]
  | inr qαβ =>
    rcases qαβ with ⟨q, α, β⟩
    rcases hw with ⟨hne, hCα, hCβ, hnz, hout⟩
    set T := α ∪ β
    let eT : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    let MT : Matrix (Fin T.card) (Fin T.card) K :=
      (principalSubmatrix M T).submatrix eT.symm eT.symm
    let qT : Fin T.card → K := fun j ↦ q (eT.symm j).1
    let αT : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (eT.symm j).1 ∈ α
    let βT : Finset (Fin T.card) := Finset.univ.filter fun j ↦ (eT.symm j).1 ∈ β
    obtain ⟨hCαT, hvalαT⟩ :=
      complementaryMatrix_inv_mulVec_restrict_superset M q Finset.subset_union_left hCα
    obtain ⟨hCβT, hvalβT⟩ :=
      complementaryMatrix_inv_mulVec_restrict_superset M q Finset.subset_union_right hCβ
    set S := αT ∩ βT
    let embT : Fin T.card ↪ Fin n :=
      ⟨fun j ↦ (eT.symm j).1, fun a b h ↦ eT.symm.injective (Subtype.ext h)⟩
    have hMT_eq : MT = M.submatrix embT embT := rfl
    by_cases hMS : MT.principalMinor S ≤ 0
    · refine ⟨S.map embT, ?_⟩
      rwa [isPV1_iff, ← Matrix.principalMinor_submatrix M embT S, ← hMT_eq]
    · push Not at hMS
      let eS : ↥Sᶜ ≃ Fin Sᶜ.card := Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)
      let M' : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) K :=
        (principalSchurComplement MT S).submatrix eS.symm eS.symm
      let q' : Fin Sᶜ.card → K := fun j ↦ schurVec MT S qT (eS.symm j)
      let α' : Finset (Fin Sᶜ.card) := Finset.univ.filter fun j ↦ (eS.symm j).1 ∈ αT
      let β' : Finset (Fin Sᶜ.card) := Finset.univ.filter fun j ↦ (eS.symm j).1 ∈ βT
      obtain ⟨hCα', hvalα'⟩ :=
        complementaryMatrix_inv_mulVec_schurComplement MT qT Finset.inter_subset_left
          (ne_of_gt hMS) hCαT
      obtain ⟨hCβ', hvalβ'⟩ :=
        complementaryMatrix_inv_mulVec_schurComplement MT qT Finset.inter_subset_right
          (ne_of_gt hMS) hCβT
      have hcoord_sd : ∀ j : Fin Sᶜ.card, (eT.symm (eS.symm j).1).1 ∈ symmDiff α β := by
        intro j
        have hxT : (eT.symm (eS.symm j).1).1 ∈ T := (eT.symm (eS.symm j).1).2
        have hxNotS : (eS.symm j).1 ∉ S := Finset.mem_compl.mp (eS.symm j).2
        simp only [T, Finset.mem_union] at hxT
        simp only [S, αT, βT, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and] at hxNotS
        simp only [Finset.mem_symmDiff]
        rcases hxT with h1 | h2
        · exact Or.inl ⟨h1, hxNotS h1⟩
        · exact Or.inr ⟨h2, fun h1 ↦ hxNotS h1 h2⟩
      have hne' : α' ≠ β' := by
        intro heq
        apply hne
        ext x
        by_cases hxT : x ∈ T
        · set y : Fin T.card := eT ⟨x, hxT⟩
          by_cases hyS : y ∈ S
          · simp only [S, αT, βT, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
              true_and, y, Equiv.symm_apply_apply] at hyS
            exact ⟨fun _ ↦ hyS.2, fun _ ↦ hyS.1⟩
          · set z : Fin Sᶜ.card := eS ⟨y, Finset.mem_compl.mpr hyS⟩
            have hz := congrArg (z ∈ ·) heq
            simp only [α', β', αT, βT, Finset.mem_filter, Finset.mem_univ, true_and, z, y,
              Equiv.symm_apply_apply] at hz
            exact eq_iff_iff.mp hz
        · have hna : x ∉ α := fun h ↦ hxT (Finset.mem_union_left _ h)
          have hnb : x ∉ β := fun h ↦ hxT (Finset.mem_union_right _ h)
          simp [hna, hnb]
      -- Conjugate by signature matrix `D` so `α'` and `β'` are sinks for `(D M' D, D q')`.
      let d : Fin Sᶜ.card → K :=
        fun j ↦ if 0 < ((complementaryMatrix α' M')⁻¹ *ᵥ q') j then 1 else -1
      let D : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) K := Matrix.diagonal d
      have hD : IsSignatureMatrix D := ⟨d, fun j ↦ by dsimp [d]; split_ifs <;> simp, rfl⟩
      let M'' : Matrix (Fin Sᶜ.card) (Fin Sᶜ.card) K := D * M' * D
      let q'' : Fin Sᶜ.card → K := D *ᵥ q'
      have hCα'' : (complementaryMatrix α' M'').det ≠ 0 := by
        rw [det_complementaryMatrix, principalMinor_conj_signatureMatrix hD]
        rwa [det_complementaryMatrix] at hCα'
      have hCβ'' : (complementaryMatrix β' M'').det ≠ 0 := by
        rw [det_complementaryMatrix, principalMinor_conj_signatureMatrix hD]
        rwa [det_complementaryMatrix] at hCβ'
      have hsinkα'' : IsSink M'' q'' α' := by
        refine ⟨hCα'', fun j ↦ ?_⟩
        rw [complementaryMatrix_conj_signatureMatrix_inv_mulVec hD α' M' q' hCα',
          Matrix.mulVec_diagonal]
        dsimp only [d]
        split_ifs with hpos
        · simpa using hpos
        · have hne0 : ((complementaryMatrix α' M')⁻¹ *ᵥ q') j ≠ 0 := by
            rw [hvalα' j, hvalαT (eS.symm j).1]
            exact (hnz _ (hcoord_sd j)).1
          have hlt : ((complementaryMatrix α' M')⁻¹ *ᵥ q') j < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos) hne0
          linarith
      have hsinkβ'' : IsSink M'' q'' β' := by
        refine ⟨hCβ'', fun j ↦ ?_⟩
        rw [complementaryMatrix_conj_signatureMatrix_inv_mulVec hD β' M' q' hCβ',
          Matrix.mulVec_diagonal]
        have hout_eq := (outmap_eq_iff q α β M (eT.symm (eS.symm j).1).1).mp
          (hout _ (hcoord_sd j))
        have hα_val : ((complementaryMatrix α' M')⁻¹ *ᵥ q') j =
            ((complementaryMatrix α M)⁻¹ *ᵥ q) (eT.symm (eS.symm j).1).1 :=
          (hvalα' j).trans (hvalαT (eS.symm j).1)
        have hβ_val : ((complementaryMatrix β' M')⁻¹ *ᵥ q') j =
            ((complementaryMatrix β M)⁻¹ *ᵥ q) (eT.symm (eS.symm j).1).1 :=
          (hvalβ' j).trans (hvalβT (eS.symm j).1)
        dsimp only [d]
        split_ifs with hpos
        · rw [one_mul, hβ_val]
          exact hout_eq.mp (hα_val ▸ hpos)
        · have hnot_pos : ¬ 0 < ((complementaryMatrix β' M')⁻¹ *ᵥ q') j := by
            rw [hβ_val]
            intro h
            exact hpos (hα_val.symm ▸ hout_eq.mpr h)
          have hne0 : ((complementaryMatrix β' M')⁻¹ *ᵥ q') j ≠ 0 := by
            rw [hβ_val]
            exact (hnz _ (hcoord_sd j)).2
          have hlt : ((complementaryMatrix β' M')⁻¹ *ᵥ q') j < 0 :=
            lt_of_le_of_ne (not_lt.mp hnot_pos) hne0
          linarith
      -- Apply Lemma 9 (`exists_pv1_of_two_sinks`) and lift back through `D`, `S`, `T`.
      obtain ⟨γ'', hγ''⟩ :=
        exists_pv1_of_two_sinks M'' (symmDiff α' β').card q'' α' β' rfl hne' hsinkα'' hsinkβ''
      rw [isPV1_iff, principalMinor_conj_signatureMatrix hD] at hγ''
      let embS : Fin Sᶜ.card ↪ ↥Sᶜ := ⟨eS.symm, eS.symm.injective⟩
      let γSc : Finset ↥Sᶜ := γ''.map embS
      have hminorSc : (principalSchurComplement MT S).principalMinor γSc ≤ 0 := by
        have hM'def : M' = (principalSchurComplement MT S).submatrix embS embS := rfl
        rwa [hM'def, Matrix.principalMinor_submatrix] at hγ''
      let embVal : ↥Sᶜ ↪ Fin T.card := ⟨Subtype.val, Subtype.val_injective⟩
      have hminorT : MT.principalMinor (S ∪ γSc.map embVal) ≤ 0 := by
        rw [principalMinor_union_eq_mul_schurComplement MT (ne_of_gt hMS) γSc]
        exact mul_nonpos_of_nonneg_of_nonpos hMS.le hminorSc
      refine ⟨(S ∪ γSc.map embVal).map embT, ?_⟩
      rwa [isPV1_iff, ← Matrix.principalMinor_submatrix M embT (S ∪ γSc.map embVal), ← hMT_eq]

/-- Every P-matrix has no `(PV3)` witness over any linearly ordered field `K`. -/
theorem IsPMatrix.not_exists_pv3 {M : Matrix (Fin n) (Fin n) K} (hM : IsPMatrix M) :
    ¬ ∃ w, IsPV3 M w := by
  rintro ⟨w, hw⟩
  obtain ⟨γ, hγ⟩ := exists_pv1_of_pv3 M hw
  exact (hM γ).not_ge hγ

end RepairedNewSinkAndPV3ToPV1

/-- Full equivalence between `IsPMatrix` and the absence of `(PV3)` witnesses over `ℚ`. -/
theorem isPMatrix_iff_not_exists_pv3 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) :
    IsPMatrix M ↔ ¬ ∃ w, IsPV3 M w := by
  constructor
  · exact IsPMatrix.not_exists_pv3
  · intro hno α
    by_contra hle
    obtain ⟨w, hw, _⟩ := exists_pv3_of_pv1 M (not_lt.mp hle)
    exact hno ⟨w, hw⟩

end TwoSinksAndPV3ToPV1

end Papers.arxiv_2110_05644
