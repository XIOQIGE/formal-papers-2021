module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan M S Shlaka, "Local Systems of Simple
   Locally Finite Associative Algebras", arXiv:2101.02276, https://arxiv.org/abs/2101.02276.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02276.OnePerfectConical
public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Concrete Witness: Finitary Infinite Matrices `M_∞(F)`

Realizes the infinite-dimensional simple locally finite non-unital associative algebra
`M_∞(F) = ⋃_{n ≥ 1} M_n(F)` via `FinMatrixInf F` (`Matrix.FinSuppMatrix ℕ F`), proves that it is
non-unital, simple, locally finite, and infinite-dimensional, and instantiates all main theorems of
`arXiv:2101.02276` (Corollary 3.8, Theorem 4.1, Theorem 5.6, Theorem 5.8, and Theorem 5.9) on
`FinMatrixInf (AlgebraicClosure ℚ)`.

## Source correspondence

- `arXiv:2101.02276`, Section 2 (`\eqref{eq:M infty}`, `main.tex:208–216`, motivating example
  `M_∞(F)` of an infinite-dimensional simple locally finite associative algebra) and joint
  non-vacuity verification for Sections 3–5.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

section FinMatrixInf

/-- The non-unital `F`-algebra `M_∞(F)` of finitary `ℕ × ℕ` matrices over `F`, realized via
`Matrix.FinSuppMatrix ℕ F`. -/
abbrev FinMatrixInf (F : Type*) [Field F] : Type _ :=
  Matrix.FinSuppMatrix ℕ F

variable {F : Type*} [Field F]

/-- `FinMatrixInf F` has no two-sided multiplicative identity (it is genuinely non-unital). -/
theorem not_exists_twoSided_one_finMatrixInf :
    ¬ ∃ E : FinMatrixInf F, ∀ A : FinMatrixInf F, E * A = A ∧ A * E = A := by
  rintro ⟨E, hE⟩
  obtain ⟨A, hA⟩ := Matrix.FinSuppMatrix.exists_mul_ne_of_infinite E
  exact hA (hE A).1

private lemma single_mul_mul_single (r i j s : ℕ) (A : FinMatrixInf F) :
    Matrix.FinSuppMatrix.single r i (1 : F) * A * Matrix.FinSuppMatrix.single j s (1 : F) =
      Matrix.FinSuppMatrix.single r s (A.entry i j) := by
  ext a b
  rw [Matrix.FinSuppMatrix.entry_mul_eq_sum_of_rowSupport_subset
      (Matrix.FinSuppMatrix.rowSupport_single_subset j s (1 : F)),
    Finset.sum_singleton,
    Matrix.FinSuppMatrix.entry_mul_eq_sum_of_colSupport_subset
      (Matrix.FinSuppMatrix.colSupport_single_subset r i (1 : F)),
    Finset.sum_singleton]
  classical
  simp only [Matrix.FinSuppMatrix.entry_single, and_true, true_and]
  by_cases hra : r = a <;> by_cases hsb : s = b <;> simp [hra, hsb]

/-- `FinMatrixInf F` is a simple non-unital ring. -/
theorem isSimpleRing_finMatrixInf : IsSimpleRing (FinMatrixInf F) := by
  refine ⟨⟨fun I ↦ ?_⟩⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ A : FinMatrixInf F, A ∈ I ∧ A ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext A
      simp only [TwoSidedIdeal.mem_bot]
      exact ⟨fun hA ↦ hall A hA, fun h0 ↦ h0 ▸ I.zero_mem⟩
    rcases hex with ⟨A, hAI, hAne0⟩
    have hex_entry : ∃ i j : ℕ, A.entry i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hAne0 (Matrix.FinSuppMatrix.ext hall)
    rcases hex_entry with ⟨i, j, hij⟩
    have hunit_mem : ∀ r s : ℕ, Matrix.FinSuppMatrix.single r s (1 : F) ∈ I := by
      intro r s
      have h1 : Matrix.FinSuppMatrix.single r i (1 : F) * A *
          Matrix.FinSuppMatrix.single j s (1 : F) ∈ I :=
        I.mul_mem_right _ _ (I.mul_mem_left _ _ hAI)
      rw [single_mul_mul_single] at h1
      have h2 : Matrix.FinSuppMatrix.single r r (A.entry i j)⁻¹ *
          Matrix.FinSuppMatrix.single r s (A.entry i j) ∈ I :=
        I.mul_mem_left _ _ h1
      rw [Matrix.FinSuppMatrix.single_mul_single_same, inv_mul_cancel₀ hij] at h2
      exact h2
    ext B
    simp only [TwoSidedIdeal.mem_top, iff_true]
    rw [← Matrix.FinSuppMatrix.sum_single_eq_of_subset (A := B)
      Finset.Subset.rfl Finset.Subset.rfl]
    refine Finset.sum_induction _ (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun r _ ↦ ?_
    refine Finset.sum_induction _ (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun s _ ↦ ?_
    have hmul : Matrix.FinSuppMatrix.single r r (B.entry r s) *
        Matrix.FinSuppMatrix.single r s (1 : F) =
        Matrix.FinSuppMatrix.single r s (B.entry r s) := by
      rw [Matrix.FinSuppMatrix.single_mul_single_same, mul_one]
    rw [← hmul]
    exact I.mul_mem_left _ _ (hunit_mem r s)

/-- `FinMatrixInf F` is infinite-dimensional over `F`. -/
theorem not_finiteDimensional_finMatrixInf : ¬ FiniteDimensional F (FinMatrixInf F) := by
  intro hfin
  let n : ℕ := Module.finrank F (FinMatrixInf F) + 1
  let emb : (Fin n → F) →ₗ[F] FinMatrixInf F :=
    { toFun := fun c ↦ ∑ k : Fin n, c k • Matrix.FinSuppMatrix.single k.1 0 (1 : F)
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext k
    have hval := congrArg (fun M : FinMatrixInf F ↦ M.entry k.1 0) hc
    have hsum : (emb c).entry k.1 0 = c k := by
      dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.FinSuppMatrix.entry_sum, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
        rw [Matrix.FinSuppMatrix.entry_smul,
          Matrix.FinSuppMatrix.entry_single_of_ne (by simp [hne]), smul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hsum] at hval
    exact hval
  have hle := LinearMap.finrank_le_finrank_of_injective hemb_inj
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  omega

private noncomputable def topLeftSubalgebra (N : ℕ) :
    NonUnitalSubalgebra F (FinMatrixInf F) where
  carrier := {A : FinMatrixInf F |
    A.rowSupport ⊆ Finset.range N ∧ A.colSupport ⊆ Finset.range N}
  zero_mem' := by simp
  add_mem' {A B} hA hB :=
    ⟨(Matrix.FinSuppMatrix.rowSupport_add_subset A B).trans (Finset.union_subset hA.1 hB.1),
      (Matrix.FinSuppMatrix.colSupport_add_subset A B).trans (Finset.union_subset hA.2 hB.2)⟩
  mul_mem' {A B} hA hB :=
    ⟨(Matrix.FinSuppMatrix.rowSupport_mul_subset A B).trans hA.1,
      (Matrix.FinSuppMatrix.colSupport_mul_subset A B).trans hB.2⟩
  smul_mem' c {A} hA :=
    ⟨(Matrix.FinSuppMatrix.rowSupport_smul_subset c A).trans hA.1,
      (Matrix.FinSuppMatrix.colSupport_smul_subset c A).trans hA.2⟩

private lemma finiteDimensional_topLeftSubalgebra (N : ℕ) :
    FiniteDimensional F (topLeftSubalgebra (F := F) N) := by
  let toMat : topLeftSubalgebra (F := F) N →ₗ[F] Matrix (Fin N) (Fin N) F :=
    { toFun := fun A i j ↦ A.1.entry i.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective toMat := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    ext i j
    by_cases hij : A.1.entry i j = 0
    · exact hij
    · have hiN : i < N :=
        Finset.mem_range.mp (A.2.1 (Matrix.FinSuppMatrix.mem_rowSupport_iff.mpr ⟨j, hij⟩))
      have hjN : j < N :=
        Finset.mem_range.mp (A.2.2 (Matrix.FinSuppMatrix.mem_colSupport_iff.mpr ⟨i, hij⟩))
      exact congrFun (congrFun hA ⟨i, hiN⟩) ⟨j, hjN⟩
  exact FiniteDimensional.of_injective toMat hinj

/-- `FinMatrixInf F` is locally finite over `F`. -/
theorem isLocallyFinite_finMatrixInf : IsLocallyFinite F (FinMatrixInf F) := by
  intro s
  let N : ℕ := s.sup fun A ↦ max (A.rowSupport.sup (· + 1)) (A.colSupport.sup (· + 1))
  refine ⟨topLeftSubalgebra N, finiteDimensional_topLeftSubalgebra N, fun A hAs ↦ ?_⟩
  have hAN : max (A.rowSupport.sup (· + 1)) (A.colSupport.sup (· + 1)) ≤ N :=
    Finset.le_sup (f := fun B : FinMatrixInf F ↦
      max (B.rowSupport.sup (· + 1)) (B.colSupport.sup (· + 1))) hAs
  refine ⟨fun i hi ↦ Finset.mem_range.mpr ?_, fun j hj ↦ Finset.mem_range.mpr ?_⟩
  · have hi_le : i + 1 ≤ A.rowSupport.sup (· + 1) := Finset.le_sup (f := (· + 1)) hi
    exact Nat.lt_of_succ_le (hi_le.trans ((le_max_left _ _).trans hAN))
  · have hj_le : j + 1 ≤ A.colSupport.sup (· + 1) := Finset.le_sup (f := (· + 1)) hj
    exact Nat.lt_of_succ_le (hj_le.trans ((le_max_right _ _).trans hAN))

end FinMatrixInf

section ConcreteWitnesses

local instance instIsSimpleRingFinMatrixInf_local {F : Type*} [Field F] :
    IsSimpleRing (FinMatrixInf F) :=
  isSimpleRing_finMatrixInf

/-- Concrete instantiation of **Corollary 3.8** on `M_∞(AlgebraicClosure ℚ)`. -/
theorem finMatrixInf_ratBar_not_isLocallyResiduallyNilpotent :
    ¬ IsLocallyResiduallyNilpotent (AlgebraicClosure ℚ)
      (FinMatrixInf (AlgebraicClosure ℚ)) :=
  not_isLocallyResiduallyNilpotent
    (isLocallyFinite_finMatrixInf (F := AlgebraicClosure ℚ))

/-- Concrete instantiation of **Theorem 4.1** on `M_∞(AlgebraicClosure ℚ)`. -/
theorem finMatrixInf_ratBar_exists_isPerfectLocalSystem :
    ∃ (ι : Type) (P : ι → NonUnitalSubalgebra (AlgebraicClosure ℚ)
      (FinMatrixInf (AlgebraicClosure ℚ))),
      IsPerfectLocalSystem P :=
  exists_isPerfectLocalSystem
    (isLocallyFinite_finMatrixInf (F := AlgebraicClosure ℚ))

/-- Concrete instantiation of **Theorem 5.6** on `M_∞(AlgebraicClosure ℚ)`. -/
theorem finMatrixInf_ratBar_exists_isOnePerfectLocalSystem :
    ∃ (ι : Type) (P : ι → NonUnitalSubalgebra (AlgebraicClosure ℚ)
      (FinMatrixInf (AlgebraicClosure ℚ))),
      IsLocalSystem P ∧ ∀ i : ι, IsOnePerfectAlgebra (AlgebraicClosure ℚ) (P i) :=
  exists_isOnePerfectLocalSystem
    (not_finiteDimensional_finMatrixInf (F := AlgebraicClosure ℚ))
    (isLocallyFinite_finMatrixInf (F := AlgebraicClosure ℚ))

/-- Concrete instantiation of **Theorem 5.8** on `M_∞(AlgebraicClosure ℚ)`. -/
theorem finMatrixInf_ratBar_exists_isConicalLocalSystem_rank_ge (N : ℕ) :
    ∃ (ι : Type) (P : ι → NonUnitalSubalgebra (AlgebraicClosure ℚ)
      (FinMatrixInf (AlgebraicClosure ℚ))),
      IsConicalLocalSystem P ∧ ∀ i : ι, N ≤ algebraRank (P i) :=
  exists_isConicalLocalSystem_rank_ge
    (not_finiteDimensional_finMatrixInf (F := AlgebraicClosure ℚ))
    (isLocallyFinite_finMatrixInf (F := AlgebraicClosure ℚ)) N

/-- Concrete instantiation of **Theorem 5.9** on `M_∞(AlgebraicClosure ℚ)`. -/
theorem finMatrixInf_ratBar_exists_isOnePerfect_isConicalLocalSystem :
    ∃ (ι : Type) (P : ι → NonUnitalSubalgebra (AlgebraicClosure ℚ)
      (FinMatrixInf (AlgebraicClosure ℚ))),
      IsConicalLocalSystem P ∧ ∀ i : ι, IsOnePerfectAlgebra (AlgebraicClosure ℚ) (P i) :=
  exists_isOnePerfect_isConicalLocalSystem
    (not_finiteDimensional_finMatrixInf (F := AlgebraicClosure ℚ))
    (isLocallyFinite_finMatrixInf (F := AlgebraicClosure ℚ))

end ConcreteWitnesses

end Papers.arxiv_2101_02276
