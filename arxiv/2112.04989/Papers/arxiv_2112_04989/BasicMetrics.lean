module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Hamming

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sum-Rank Ambient Spaces, Weights, Profiles, and Singleton Bound

Formalization of Section 2.1–2.2 of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023),
under standard Lean axioms.

## Main declarations

* `MatSumRank`, `VecSumRank`, `vecFlatEquiv`, `flatCode`, `sumRankDot`, `sumRankDual`
* `matColSpace`, `matSumRankSupport`, `matSumRankSupportSubmodule`, `matRankList`,
  `matRankProfile`, `matSumRankWeight`, `matSumRankDist`, `matCodeMinDist`, `matCodeSupport`,
  `IsMatSumRankNondegenerate`
* `vecRank`, `vecSumRankWeight`, `vecSumRankDist`, `vecCodeMinDist`, `IsMSRD`, `IsOneWeight`,
  `vecRankList`, `vecRankProfile`, `IsConstantRankProfile`, `singleton_bound_sumRank`

## Source correspondence

* `main.tex` (Section 2, ambient spaces, matrix/vector
  sum-rank metrics, rank-profiles, MSRD codes, and Theorem `th:Singletonbound`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix

theorem nat_sum_eq_one_iff {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (h : ∑ k : ι, f k = 1) : ∃ k : ι, f k = 1 ∧ ∀ k' ≠ k, f k' = 0 := by
  classical
  have hne : ∃ k : ι, f k ≠ 0 := by by_contra h0; push Not at h0; simp [h0] at h
  obtain ⟨k, _⟩ := hne
  have hle : f k ≤ ∑ r : ι, f r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨k, by omega, fun k' hk' ↦ ?_⟩
  have hle2 : f k + f k' ≤ ∑ r : ι, f r := by
    rw [← Finset.sum_pair hk'.symm]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem iSup₂_pi_univ_eq_pi {R ι : Type*} {M : ι → Type*} [Semiring R] [Finite ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {α : Type*} (S : Set α)
    (p : α → (i : ι) → Submodule R (M i)) :
    (⨆ x ∈ S, Submodule.pi Set.univ (p x)) = Submodule.pi Set.univ (fun i ↦ ⨆ x ∈ S, p x i) := by
  cases nonempty_fintype ι
  refine le_antisymm
    (iSup₂_le fun _ hx ↦ Submodule.pi_mono fun i _ ↦ le_biSup (fun y ↦ p y i) hx) ?_
  intro y hy
  classical
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hle : (⨆ x ∈ S, p x i) ≤
      (⨆ x ∈ S, Submodule.pi Set.univ (p x)).comap (LinearMap.single R M i) := by
    refine iSup₂_le fun x hx u hu ↦ Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx ?_)
    intro j _; by_cases hj : j = i
    · subst hj; simpa using hu
    · simp [LinearMap.single_apply, hj]
  exact hle (hy i trivial)

theorem pi_univ_eq_top_iff {R ι : Type*} {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : (i : ι) → Submodule R (M i)) :
    (∀ i, p i = ⊤) ↔ Submodule.pi Set.univ p = ⊤ := by
  refine ⟨fun h ↦ by ext x; simp [h], fun h i ↦ ?_⟩
  ext u; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  classical
  have hmem : Pi.single i u ∈ Submodule.pi Set.univ p := h ▸ Submodule.mem_top
  simpa using hmem i trivial

/-! ### 1. Ambient spaces and matrix sum-rank notions -/

section AmbientSpaces

/-- The ambient space $\bigoplus_{i=1}^t F^{n_i \times m_i}$ of $t$-tuples of matrices. -/
abbrev MatSumRank (F : Type*) {t : ℕ} (n m : Fin t → ℕ) :=
  (i : Fin t) → Matrix (Fin (n i)) (Fin (m i)) F

/-- The ambient vector sum-rank space $\bigoplus_{i=1}^t E^{n_i}$ of $t$-tuples of vectors. -/
abbrev VecSumRank (E : Type*) {t : ℕ} (n : Fin t → ℕ) := (i : Fin t) → Fin (n i) → E

/-- Flattening equivalence identifying `VecSumRank E n` with `(Σ i : Fin t, Fin (n i)) → E`. -/
def vecFlatEquiv {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ} :
    VecSumRank E n ≃ₗ[E] ((Σ i : Fin t, Fin (n i)) → E) :=
  (LinearEquiv.piCurry E (fun (i : Fin t) (_ : Fin (n i)) ↦ E)).symm

@[simp] theorem vecFlatEquiv_apply {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ}
    (x : VecSumRank E n) (p : Σ i : Fin t, Fin (n i)) : vecFlatEquiv x p = x p.1 p.2 := rfl

@[simp] theorem vecFlatEquiv_symm_apply {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ}
    (y : (Σ i : Fin t, Fin (n i)) → E) (i : Fin t) (j : Fin (n i)) :
    vecFlatEquiv.symm y i j = y ⟨i, j⟩ := rfl

/-- View a vector sum-rank code as a `TauCeti.LinearCode` over `Σ i : Fin t, Fin (n i)`. -/
def flatCode {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) : TauCeti.LinearCode E (Σ i : Fin t, Fin (n i)) :=
  C.map vecFlatEquiv.toLinearMap

theorem flatCode_def {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) : flatCode C = C.map vecFlatEquiv.toLinearMap := rfl

@[simp] theorem mem_flatCode_iff {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {y : (Σ i : Fin t, Fin (n i)) → E} :
    y ∈ flatCode C ↔ vecFlatEquiv.symm y ∈ C := Submodule.mem_map_equiv C

@[simp] theorem finrank_flatCode {E : Type*} [Field E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) : Module.finrank E (flatCode C) = Module.finrank E C :=
  vecFlatEquiv.finrank_map_eq C

theorem flatCode_injective {E : Type*} [Semiring E] {t : ℕ} {n : Fin t → ℕ} :
    Function.Injective (flatCode (E := E) (t := t) (n := n)) :=
  Submodule.map_injective_of_injective vecFlatEquiv.injective

/-- The standard inner product $\sum_{i=1}^t x_i \cdot y_i$ on `VecSumRank E n`. -/
def sumRankDot {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    (x y : VecSumRank E n) : E := ∑ i : Fin t, x i ⬝ᵥ y i

theorem sumRankDot_def {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    (x y : VecSumRank E n) : sumRankDot x y = ∑ i : Fin t, x i ⬝ᵥ y i := rfl

theorem sumRankDot_eq_dotProduct {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    (x y : VecSumRank E n) : sumRankDot x y = vecFlatEquiv x ⬝ᵥ vecFlatEquiv y := by
  simp only [sumRankDot, dotProduct, vecFlatEquiv_apply, Fintype.sum_sigma]

/-- The dual code $C^\perp \le \mathrm{VecSumRank}\,E\,n$ for `sumRankDot`. -/
def sumRankDual {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) : Submodule E (VecSumRank E n) :=
  ((flatCode C).euclideanDual).comap vecFlatEquiv.toLinearMap

theorem sumRankDual_def {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    sumRankDual C = ((flatCode C).euclideanDual).comap vecFlatEquiv.toLinearMap := rfl

@[simp] theorem mem_sumRankDual_iff {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {y : VecSumRank E n} :
    y ∈ sumRankDual C ↔ ∀ x ∈ C, sumRankDot x y = 0 := by
  simp only [sumRankDual_def, Submodule.mem_comap, LinearEquiv.coe_coe,
    Submodule.mem_euclideanDual, mem_flatCode_iff]
  exact ⟨fun h x hx ↦ by simpa [sumRankDot_eq_dotProduct] using h (vecFlatEquiv x) (by simpa),
    fun h u hu ↦ by simpa [sumRankDot_eq_dotProduct] using h (vecFlatEquiv.symm u) hu⟩

@[simp] theorem flatCode_sumRankDual {E : Type*} [CommSemiring E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    flatCode (sumRankDual C) = (flatCode C).euclideanDual := by
  ext u; simp only [mem_flatCode_iff, mem_sumRankDual_iff, Submodule.mem_euclideanDual,
    sumRankDot_eq_dotProduct]
  exact ⟨fun h x hx ↦ by simpa using h (vecFlatEquiv.symm x) hx,
    fun h x hx ↦ h (vecFlatEquiv x) (by simpa)⟩

@[simp] theorem sumRankDual_sumRankDual {E : Type*} [Field E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) : sumRankDual (sumRankDual C) = C := by
  apply flatCode_injective
  rw [flatCode_sumRankDual, flatCode_sumRankDual, Submodule.euclideanDual_euclideanDual]

theorem finrank_add_finrank_sumRankDual {E : Type*} [Field E] {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    Module.finrank E C + Module.finrank E (sumRankDual C) = ∑ i : Fin t, n i := by
  have h := Submodule.finrank_add_finrank_euclideanDual (flatCode C)
  rw [finrank_flatCode, ← flatCode_sumRankDual, finrank_flatCode, Fintype.card_sigma] at h
  simpa only [Fintype.card_fin] using h

end AmbientSpaces

section MatrixSumRank

variable {F : Type*} [Field F] {t : ℕ} {n m : Fin t → ℕ}

/-- The column space $\mathrm{colsp}(X) \le F^n$ of a matrix $X \in F^{n \times m}$. -/
def matColSpace {n₀ m₀ : ℕ} (X : Matrix (Fin n₀) (Fin m₀) F) : Submodule F (Fin n₀ → F) :=
  Submodule.span F (Set.range fun j i ↦ X i j)

theorem matColSpace_def {n₀ m₀ : ℕ} (X : Matrix (Fin n₀) (Fin m₀) F) :
    matColSpace X = Submodule.span F (Set.range fun j i ↦ X i j) := rfl

theorem matColSpace_eq_range_mulVecLin {n₀ m₀ : ℕ} (X : Matrix (Fin n₀) (Fin m₀) F) :
    matColSpace X = LinearMap.range X.mulVecLin := by
  rw [matColSpace_def, Matrix.range_mulVecLin]; rfl

@[simp] theorem matColSpace_zero (n₀ m₀ : ℕ) :
    matColSpace (0 : Matrix (Fin n₀) (Fin m₀) F) = ⊥ := by
  rw [matColSpace_eq_range_mulVecLin, Matrix.mulVecLin_zero, LinearMap.range_zero]

@[simp] theorem matColSpace_eq_bot_iff {n₀ m₀ : ℕ} {X : Matrix (Fin n₀) (Fin m₀) F} :
    matColSpace X = ⊥ ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact matColSpace_zero n₀ m₀⟩
  rw [matColSpace_def, Submodule.span_eq_bot] at h
  ext i j; exact congrFun (h (fun i' ↦ X i' j) ⟨j, rfl⟩) i

/-- The blockwise sum-rank support of `X : MatSumRank F n m`. -/
def matSumRankSupport (X : MatSumRank F n m) : (i : Fin t) → Submodule F (Fin (n i) → F) :=
  fun i ↦ matColSpace (X i)

/-- The sum-rank support of `X : MatSumRank F n m` as a submodule of `VecSumRank F n`. -/
def matSumRankSupportSubmodule (X : MatSumRank F n m) : Submodule F (VecSumRank F n) :=
  Submodule.pi Set.univ (matSumRankSupport X)

/-- The rank-list $\rho(X) = (\dim(\mathrm{colsp}(X_1)), \dots, \dim(\mathrm{colsp}(X_t)))$. -/
noncomputable def matRankList (X : MatSumRank F n m) : Fin t → ℕ :=
  fun i ↦ Module.finrank F (matColSpace (X i))

@[simp] theorem matRankList_eq_rank (X : MatSumRank F n m) (i : Fin t) :
    matRankList X i = (X i).rank := by rw [matRankList, matColSpace_eq_range_mulVecLin, Matrix.rank]

/-- The rank-profile $\mu(X)$, obtained by sorting `matRankList X` in non-increasing order. -/
noncomputable def matRankProfile (X : MatSumRank F n m) : Fin t → ℕ :=
  matRankList X ∘ Tuple.sortDesc (matRankList X)

theorem matRankProfile_def (X : MatSumRank F n m) :
    matRankProfile X = matRankList X ∘ Tuple.sortDesc (matRankList X) := rfl

theorem antitone_matRankProfile (X : MatSumRank F n m) : Antitone (matRankProfile X) :=
  Tuple.antitone_sortDesc (matRankList X)

theorem list_ofFn_matRankProfile_perm (X : MatSumRank F n m) :
    (List.ofFn (matRankProfile X)).Perm (List.ofFn (matRankList X)) :=
  (Tuple.sortDesc (matRankList X)).ofFn_comp_perm (matRankList X)

theorem multiset_ofFn_matRankProfile (X : MatSumRank F n m) :
    (List.ofFn (matRankProfile X) : Multiset ℕ) = (List.ofFn (matRankList X) : Multiset ℕ) :=
  Multiset.coe_eq_coe.mpr (list_ofFn_matRankProfile_perm X)

theorem matRankProfile_eq_of_comp_perm {X : MatSumRank F n m} {m' : Fin t → ℕ}
    {Y : MatSumRank F n m'} (σ : Equiv.Perm (Fin t)) (h : matRankList Y = matRankList X ∘ σ) :
    matRankProfile Y = matRankProfile X := by
  rw [matRankProfile, matRankProfile, h]; exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- The sum-rank weight $\mathrm{w}_{\mathrm{srk}}(X) = \sum_{i=1}^t \mathrm{rk}(X_i)$. -/
noncomputable def matSumRankWeight (X : MatSumRank F n m) : ℕ := ∑ i : Fin t, (X i).rank

theorem matSumRankWeight_def (X : MatSumRank F n m) :
    matSumRankWeight X = ∑ i : Fin t, (X i).rank := rfl

theorem sum_matRankProfile (X : MatSumRank F n m) :
    ∑ j : Fin t, matRankProfile X j = matSumRankWeight X := by
  rw [matRankProfile, matSumRankWeight_def]
  have hsum := Fintype.sum_equiv (Tuple.sortDesc (matRankList X))
    (fun j ↦ matRankList X (Tuple.sortDesc (matRankList X) j)) (matRankList X) (fun _ ↦ rfl)
  simpa [matRankList_eq_rank] using hsum

private def piUnivLinearEquiv {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : (i : ι) → Submodule R (M i)) :
    ↥(Submodule.pi Set.univ p) ≃ₗ[R] (i : ι) → ↥(p i) where
  toFun x i := ⟨x.1 i, x.2 i trivial⟩
  invFun y := ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem matSumRankWeight_eq_finrank_supportSubmodule (X : MatSumRank F n m) :
    matSumRankWeight X = Module.finrank F ↥(matSumRankSupportSubmodule X) := by
  rw [matSumRankWeight_def, matSumRankSupportSubmodule,
    (piUnivLinearEquiv (matSumRankSupport X)).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (X i).rank = Module.finrank F ↥(matColSpace (X i))
  rw [matColSpace_eq_range_mulVecLin, Matrix.rank]

@[simp] theorem matSumRankWeight_zero : matSumRankWeight (0 : MatSumRank F n m) = 0 := by
  simp [matSumRankWeight]

@[simp] theorem matSumRankWeight_eq_zero_iff {X : MatSumRank F n m} :
    matSumRankWeight X = 0 ↔ X = 0 := by
  simp only [matSumRankWeight, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    ← matRankList_eq_rank, matRankList, Submodule.finrank_eq_zero, matColSpace_eq_bot_iff,
    funext_iff, Pi.zero_apply]

@[simp] theorem matSumRankWeight_neg (X : MatSumRank F n m) :
    matSumRankWeight (-X) = matSumRankWeight X := by
  simp only [matSumRankWeight, Pi.neg_apply, ← neg_one_smul F (X _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

theorem matSumRankWeight_smul {c : F} (hc : c ≠ 0) (X : MatSumRank F n m) :
    matSumRankWeight (c • X) = matSumRankWeight X :=
  Finset.sum_congr rfl fun _ _ ↦
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

private theorem rank_add_le {n₀ m₀ : ℕ} (A B : Matrix (Fin n₀) (Fin m₀) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, ← matColSpace_eq_range_mulVecLin,
    ← matColSpace_eq_range_mulVecLin, ← matColSpace_eq_range_mulVecLin]
  have hle : matColSpace (A + B) ≤ matColSpace A ⊔ matColSpace B := by
    rw [matColSpace_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (matColSpace A) (matColSpace B)
  exact (Submodule.finrank_mono hle).trans (by omega)

theorem matSumRankWeight_add_le (X Y : MatSumRank F n m) :
    matSumRankWeight (X + Y) ≤ matSumRankWeight X + matSumRankWeight Y := by
  simp only [matSumRankWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ rank_add_le (X i) (Y i)

/-- The sum-rank distance $\mathrm{d}_{\mathrm{srk}}(X, Y) = \mathrm{w}_{\mathrm{srk}}(X - Y)$. -/
noncomputable def matSumRankDist (X Y : MatSumRank F n m) : ℕ := matSumRankWeight (X - Y)

theorem matSumRankDist_def (X Y : MatSumRank F n m) :
    matSumRankDist X Y = matSumRankWeight (X - Y) := rfl

@[simp] theorem matSumRankDist_self (X : MatSumRank F n m) : matSumRankDist X X = 0 := by
  simp [matSumRankDist]

@[simp] theorem matSumRankDist_eq_zero_iff {X Y : MatSumRank F n m} :
    matSumRankDist X Y = 0 ↔ X = Y := by
  rw [matSumRankDist, matSumRankWeight_eq_zero_iff, sub_eq_zero]

theorem matSumRankDist_comm (X Y : MatSumRank F n m) :
    matSumRankDist X Y = matSumRankDist Y X := by
  rw [matSumRankDist, ← neg_sub Y X, matSumRankWeight_neg, matSumRankDist]

theorem matSumRankDist_triangle (X Y Z : MatSumRank F n m) :
    matSumRankDist X Z ≤ matSumRankDist X Y + matSumRankDist Y Z := by
  rw [matSumRankDist, show X - Z = (X - Y) + (Y - Z) by abel]; exact matSumRankWeight_add_le _ _

/-- The minimum sum-rank distance of a matrix sum-rank code `C ≤ MatSumRank F n m`. -/
noncomputable def matCodeMinDist (C : Submodule F (MatSumRank F n m)) : ℕ :=
  sInf {w | ∃ X ∈ C, X ≠ 0 ∧ matSumRankWeight X = w}

theorem matCodeMinDist_def (C : Submodule F (MatSumRank F n m)) :
    matCodeMinDist C = sInf {w | ∃ X ∈ C, X ≠ 0 ∧ matSumRankWeight X = w} := rfl

theorem matCodeMinDist_le {C : Submodule F (MatSumRank F n m)} {X : MatSumRank F n m}
    (hX : X ∈ C) (hX0 : X ≠ 0) : matCodeMinDist C ≤ matSumRankWeight X :=
  Nat.sInf_le ⟨X, hX, hX0, rfl⟩

theorem exists_matSumRankWeight_eq_matCodeMinDist {C : Submodule F (MatSumRank F n m)}
    (hC : C ≠ ⊥) : ∃ X ∈ C, X ≠ 0 ∧ matSumRankWeight X = matCodeMinDist C := by
  obtain ⟨X, hXC, hX0⟩ := C.ne_bot_iff.mp hC
  exact Nat.sInf_mem (s := {w | ∃ Y ∈ C, Y ≠ 0 ∧ matSumRankWeight Y = w})
    ⟨matSumRankWeight X, X, hXC, hX0, rfl⟩

/-- The blockwise sum-rank support of a matrix code `C`. -/
def matCodeSupport (C : Submodule F (MatSumRank F n m)) :
    (i : Fin t) → Submodule F (Fin (n i) → F) := fun i ↦ ⨆ X ∈ C, matColSpace (X i)

theorem matCodeSupport_def (C : Submodule F (MatSumRank F n m)) :
    matCodeSupport C = fun i ↦ ⨆ X ∈ C, matColSpace (X i) := rfl

/-- The sum-rank support of a matrix code `C` as a submodule of `VecSumRank F n`. -/
def matCodeSupportSubmodule (C : Submodule F (MatSumRank F n m)) :
    Submodule F (VecSumRank F n) := ⨆ X ∈ C, matSumRankSupportSubmodule X

theorem matCodeSupportSubmodule_eq_pi (C : Submodule F (MatSumRank F n m)) :
    matCodeSupportSubmodule C = Submodule.pi Set.univ (matCodeSupport C) :=
  iSup₂_pi_univ_eq_pi (C : Set (MatSumRank F n m)) matSumRankSupport

/-- A matrix sum-rank code is *sum-rank nondegenerate* if its support is the whole ambient space. -/
def IsMatSumRankNondegenerate (C : Submodule F (MatSumRank F n m)) : Prop :=
  ∀ i : Fin t, matCodeSupport C i = ⊤

theorem isMatSumRankNondegenerate_def (C : Submodule F (MatSumRank F n m)) :
    IsMatSumRankNondegenerate C = (∀ i : Fin t, matCodeSupport C i = ⊤) := rfl

@[simp, grind =] theorem isMatSumRankNondegenerate_iff {C : Submodule F (MatSumRank F n m)} :
    IsMatSumRankNondegenerate C ↔ ∀ i : Fin t, matCodeSupport C i = ⊤ := Iff.rfl

theorem isMatSumRankNondegenerate_iff_supportSubmodule_eq_top
    {C : Submodule F (MatSumRank F n m)} :
    IsMatSumRankNondegenerate C ↔ matCodeSupportSubmodule C = ⊤ := by
  rw [isMatSumRankNondegenerate_iff, matCodeSupportSubmodule_eq_pi, pi_univ_eq_top_iff]

end MatrixSumRank

/-! ### 2. Vector sum-rank notions and the Singleton bound -/

section VectorSumRank

/-- The $F$-rank $\mathrm{rk}_q(v) = \dim_F \langle v_1, \dots, v_n \rangle_F$ of $v \in E^n$. -/
noncomputable def vecRank (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n₀ : ℕ}
    (v : Fin n₀ → E) : ℕ := Module.finrank F (Submodule.span F (Set.range v))

/-- The $F$-sum-rank weight $\mathrm{w}(x) = \sum_{i=1}^t \mathrm{rk}_q(x_i)$. -/
noncomputable def vecSumRankWeight (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (x : VecSumRank E n) : ℕ := ∑ i : Fin t, vecRank F (x i)

/-- The $F$-sum-rank distance $\mathrm{d}(x, y) = \mathrm{w}(x - y)$ on `VecSumRank E n`. -/
noncomputable def vecSumRankDist (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (x y : VecSumRank E n) : ℕ := vecSumRankWeight F (x - y)

/-- The minimum sum-rank distance of a vector sum-rank code `C ≤ VecSumRank E n`. -/
noncomputable def vecCodeMinDist (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) : ℕ :=
  sInf {w | ∃ x ∈ C, x ≠ 0 ∧ vecSumRankWeight F x = w}

/-- The rank-list $\rho(x) = (\mathrm{rk}_q(x_1), \dots, \mathrm{rk}_q(x_t))$. -/
noncomputable def vecRankList (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (x : VecSumRank E n) : Fin t → ℕ := fun i ↦ vecRank F (x i)

/-- The rank-profile $\mu(x)$ of $x \in \mathrm{VecSumRank}\,E\,n$, sorted non-increasingly. -/
noncomputable def vecRankProfile (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (x : VecSumRank E n) : Fin t → ℕ :=
  vecRankList F x ∘ Tuple.sortDesc (vecRankList F x)

/-- A code $C$ is *Maximum Sum-Rank Distance* (MSRD) if $\dim_E C \ge 1$ and
$d(C) = N - \dim_E C + 1$. -/
def IsMSRD (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) : Prop :=
  1 ≤ Module.finrank E C ∧ vecCodeMinDist F C = (∑ i : Fin t, n i) - Module.finrank E C + 1

/-- A code $C$ is *one-weight* of weight $w$ if every nonzero codeword has sum-rank weight $w$. -/
def IsOneWeight (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) (w : ℕ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → vecSumRankWeight F c = w

/-- A code $C$ has *constant rank-profile* $\mu$ if every nonzero codeword has
rank-profile $\mu$. -/
def IsConstantRankProfile (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) (μ : Fin t → ℕ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → vecRankProfile F c = μ

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {t : ℕ} {n : Fin t → ℕ}

theorem vecRank_def {n₀ : ℕ} (v : Fin n₀ → E) :
    vecRank F v = Module.finrank F (Submodule.span F (Set.range v)) := rfl

theorem vecRank_le {n₀ : ℕ} (v : Fin n₀ → E) : vecRank F v ≤ n₀ :=
  (finrank_range_le_card v).trans (by simp)

theorem vecRank_le_finrank [Module.Finite F E] {n₀ : ℕ} (v : Fin n₀ → E) :
    vecRank F v ≤ Module.finrank F E := Submodule.finrank_le _

@[simp] theorem vecRank_zero (n₀ : ℕ) : vecRank F (0 : Fin n₀ → E) = 0 := by
  rw [vecRank_def, show Submodule.span F (Set.range (0 : Fin n₀ → E)) = ⊥ from
    Submodule.span_eq_bot.mpr fun _ ⟨_, h⟩ ↦ h.symm, finrank_bot]

@[simp] theorem vecRank_eq_zero_iff {n₀ : ℕ} {v : Fin n₀ → E} : vecRank F v = 0 ↔ v = 0 := by
  have hfin : Module.Finite F ↥(Submodule.span F (Set.range v)) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  rw [vecRank_def, Submodule.finrank_eq_zero, Submodule.span_eq_bot]; simp [funext_iff]

@[simp] theorem vecRank_neg {n₀ : ℕ} (v : Fin n₀ → E) : vecRank F (-v) = vecRank F v := by
  rw [vecRank_def, vecRank_def, show Submodule.span F (Set.range (-v)) =
      Submodule.span F (Set.range v) from by
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      exact neg_neg (v i) ▸ Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self i))]

theorem vecRank_smul {n₀ : ℕ} {a : E} (ha : a ≠ 0) (v : Fin n₀ → E) :
    vecRank F (a • v) = vecRank F v := by
  rw [vecRank_def, vecRank_def]
  let f : E ≃ₗ[F] E := LinearEquiv.ofBijective (Algebra.lmul F E a)
    ⟨fun x y h ↦ mul_left_cancel₀ ha (by simpa using h), fun y ↦ ⟨a⁻¹ * y, by simp [ha]⟩⟩
  have hmap : (Submodule.span F (Set.range v)).map f.toLinearMap =
      Submodule.span F (Set.range (a • v)) := by
    rw [Submodule.map_span, ← Set.range_comp]; congr 2
  rw [← hmap]; exact f.finrank_map_eq _

theorem vecRank_add_le {n₀ : ℕ} (u v : Fin n₀ → E) :
    vecRank F (u + v) ≤ vecRank F u + vecRank F v := by
  rw [vecRank_def, vecRank_def, vecRank_def]
  have hle : Submodule.span F (Set.range (u + v)) ≤
      Submodule.span F (Set.range u) ⊔ Submodule.span F (Set.range v) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i)))
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i)))
  have hfu : Module.Finite F ↥(Submodule.span F (Set.range u)) :=
    Module.Finite.span_of_finite F (Set.finite_range u)
  have hfv : Module.Finite F ↥(Submodule.span F (Set.range v)) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (Set.range u)) (Submodule.span F (Set.range v))
  exact (Submodule.finrank_mono hle).trans (by omega)

theorem vecRank_sub_le {n₀ : ℕ} (u v : Fin n₀ → E) :
    vecRank F (u - v) ≤ vecRank F u + vecRank F v := by
  rw [sub_eq_add_neg]; simpa only [vecRank_neg] using vecRank_add_le (F := F) u (-v)

theorem vecRank_vecMul_le {n₀ m₀ : ℕ} (v : Fin n₀ → E) (A : Matrix (Fin n₀) (Fin m₀) F) :
    vecRank F (v ᵥ* A.map (algebraMap F E)) ≤ vecRank F v := by
  rw [vecRank_def, vecRank_def]
  have hfin : Module.Finite F ↥(Submodule.span F (Set.range v)) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_); rintro _ ⟨j, rfl⟩
  change (∑ i : Fin n₀, v i * algebraMap F E (A i j)) ∈ Submodule.span F (Set.range v)
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ (A i j) (Submodule.subset_span (Set.mem_range_self i))

@[simp] theorem vecRank_vecMul_gl {n₀ : ℕ} (v : Fin n₀ → E) (A : GL (Fin n₀) F) :
    vecRank F (v ᵥ* A.1.map (algebraMap F E)) = vecRank F v := by
  refine le_antisymm (vecRank_vecMul_le v A.1) ?_
  have hmap1 : (1 : Matrix (Fin n₀) (Fin n₀) F).map (algebraMap F E) = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite]
  have hinv : (v ᵥ* A.1.map (algebraMap F E)) ᵥ* (A⁻¹).1.map (algebraMap F E) = v := by
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      hmap1, Matrix.vecMul_one]
  simpa only [hinv] using vecRank_vecMul_le (v ᵥ* A.1.map (algebraMap F E)) (A⁻¹).1

theorem vecRank_algebraMap_comp_le_one {m : ℕ} (u : Fin m → F) :
    vecRank F (algebraMap F E ∘ u) ≤ 1 := by
  rw [vecRank_def]
  have hle : Submodule.span F (Set.range (algebraMap F E ∘ u)) ≤ Submodule.span F {(1 : E)} := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ (u i) (Submodule.subset_span (Set.mem_singleton 1))
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card {(1 : E)})

theorem vecRank_eq_one_iff_exists_smul_algebraMap {m : ℕ} {v : Fin m → E}
    (hv : vecRank F v = 1) :
    ∃ (c : Eˣ) (u : Fin m → F), u ≠ 0 ∧ v = (c : E) • (algebraMap F E ∘ u) := by
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv0; have hr₀' : v r₀ ≠ 0 := hr₀
  let c : Eˣ := Units.mk0 (v r₀) hr₀'
  have hspan_c : Submodule.span F {(c : E)} = Submodule.span F (Set.range v) := by
    have hle : Submodule.span F {(c : E)} ≤ Submodule.span F (Set.range v) := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (Submodule.subset_span (Set.mem_range_self r₀)))
    have hfin : Module.Finite F ↥(Submodule.span F (Set.range v)) :=
      Module.Finite.span_of_finite F (Set.finite_range v)
    exact Submodule.eq_of_le_of_finrank_le hle
      (by rw [finrank_span_singleton c.ne_zero, ← vecRank_def, hv])
  have hmem (r : Fin m) : ∃ α : F, v r = (c : E) * algebraMap F E α := by
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
      (hspan_c.symm ▸ Submodule.subset_span (Set.mem_range_self r))
    exact ⟨α, by rw [← hα, Algebra.smul_def, mul_comm]⟩
  choose u hu using hmem
  refine ⟨c, u, fun hu0 ↦ ?_, funext fun r ↦ by simp [hu r]⟩
  have h0 := hu r₀; rw [hu0, Pi.zero_apply, map_zero, mul_zero] at h0; exact hr₀' h0

theorem vecRank_piSingle_one {m : ℕ} (r : Fin m) :
    vecRank F (Pi.single r (1 : E) : Fin m → E) = 1 := by
  have hne : (Pi.single r (1 : E) : Fin m → E) ≠ 0 := fun h0 ↦ by
    have h1 : (1 : E) = 0 := by simpa using congrFun h0 r
    exact one_ne_zero h1
  have hle : vecRank F (Pi.single r (1 : E) : Fin m → E) ≤ 1 := by
    have : (Pi.single r (1 : E) : Fin m → E) =
        algebraMap F E ∘ (Pi.single r (1 : F) : Fin m → F) := by
      ext j; by_cases hj : j = r <;> simp [hj]
    rw [this]; exact vecRank_algebraMap_comp_le_one _
  have hpos : 0 < vecRank F (Pi.single r (1 : E) : Fin m → E) :=
    Nat.pos_of_ne_zero (fun h0 ↦ hne (vecRank_eq_zero_iff.mp h0))
  omega

theorem vecSumRankWeight_def (x : VecSumRank E n) :
    vecSumRankWeight F x = ∑ i : Fin t, vecRank F (x i) := rfl

theorem vecSumRankWeight_le_sum (x : VecSumRank E n) :
    vecSumRankWeight F x ≤ ∑ i : Fin t, n i := Finset.sum_le_sum fun i _ ↦ vecRank_le (x i)

@[simp] theorem vecSumRankWeight_zero : vecSumRankWeight F (0 : VecSumRank E n) = 0 := by
  simp [vecSumRankWeight]

@[simp] theorem vecSumRankWeight_eq_zero_iff {x : VecSumRank E n} :
    vecSumRankWeight F x = 0 ↔ x = 0 := by simp [vecSumRankWeight, funext_iff]

@[simp] theorem vecSumRankWeight_neg (x : VecSumRank E n) :
    vecSumRankWeight F (-x) = vecSumRankWeight F x := by simp [vecSumRankWeight]

theorem vecSumRankWeight_smul {a : E} (ha : a ≠ 0) (x : VecSumRank E n) :
    vecSumRankWeight F (a • x) = vecSumRankWeight F x := by simp [vecSumRankWeight, vecRank_smul ha]

theorem vecSumRankWeight_add_le (x y : VecSumRank E n) :
    vecSumRankWeight F (x + y) ≤ vecSumRankWeight F x + vecSumRankWeight F y := by
  simp only [vecSumRankWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ vecRank_add_le (x i) (y i)

theorem vecSumRankDist_def (x y : VecSumRank E n) :
    vecSumRankDist F x y = vecSumRankWeight F (x - y) := rfl

@[simp] theorem vecSumRankDist_self (x : VecSumRank E n) : vecSumRankDist F x x = 0 := by
  simp [vecSumRankDist]

@[simp] theorem vecSumRankDist_eq_zero_iff {x y : VecSumRank E n} :
    vecSumRankDist F x y = 0 ↔ x = y := by
  rw [vecSumRankDist, vecSumRankWeight_eq_zero_iff, sub_eq_zero]

theorem vecSumRankDist_comm (x y : VecSumRank E n) :
    vecSumRankDist F x y = vecSumRankDist F y x := by
  rw [vecSumRankDist, ← neg_sub y x, vecSumRankWeight_neg, vecSumRankDist]

theorem vecSumRankDist_triangle (x y z : VecSumRank E n) :
    vecSumRankDist F x z ≤ vecSumRankDist F x y + vecSumRankDist F y z := by
  rw [vecSumRankDist, show x - z = (x - y) + (y - z) by abel]; exact vecSumRankWeight_add_le _ _

theorem vecCodeMinDist_def (C : Submodule E (VecSumRank E n)) :
    vecCodeMinDist F C = sInf {w | ∃ x ∈ C, x ≠ 0 ∧ vecSumRankWeight F x = w} := rfl

theorem vecCodeMinDist_le {C : Submodule E (VecSumRank E n)} {x : VecSumRank E n}
    (hx : x ∈ C) (hx0 : x ≠ 0) : vecCodeMinDist F C ≤ vecSumRankWeight F x :=
  Nat.sInf_le ⟨x, hx, hx0, rfl⟩

theorem exists_vecSumRankWeight_eq_vecCodeMinDist {C : Submodule E (VecSumRank E n)}
    (hC : C ≠ ⊥) : ∃ x ∈ C, x ≠ 0 ∧ vecSumRankWeight F x = vecCodeMinDist F C := by
  obtain ⟨x, hxC, hx0⟩ := C.ne_bot_iff.mp hC
  exact Nat.sInf_mem (s := {w | ∃ y ∈ C, y ≠ 0 ∧ vecSumRankWeight F y = w})
    ⟨vecSumRankWeight F x, x, hxC, hx0, rfl⟩

theorem vecRankProfile_def (x : VecSumRank E n) :
    vecRankProfile F x = vecRankList F x ∘ Tuple.sortDesc (vecRankList F x) := rfl

theorem antitone_vecRankProfile (x : VecSumRank E n) : Antitone (vecRankProfile F x) :=
  Tuple.antitone_sortDesc (vecRankList F x)

theorem sum_vecRankProfile (x : VecSumRank E n) :
    ∑ j : Fin t, vecRankProfile F x j = vecSumRankWeight F x :=
  Fintype.sum_equiv (Tuple.sortDesc (vecRankList F x))
    (fun j ↦ vecRankList F x (Tuple.sortDesc (vecRankList F x) j)) (vecRankList F x) (fun _ ↦ rfl)

theorem isMSRD_def (C : Submodule E (VecSumRank E n)) :
    IsMSRD F C ↔
      1 ≤ Module.finrank E C ∧ vecCodeMinDist F C = (∑ i : Fin t, n i) - Module.finrank E C + 1 :=
  Iff.rfl

theorem isOneWeight_def (C : Submodule E (VecSumRank E n)) (w : ℕ) :
    IsOneWeight F C w ↔ ∀ c ∈ C, c ≠ 0 → vecSumRankWeight F c = w := Iff.rfl

theorem isConstantRankProfile_def (C : Submodule E (VecSumRank E n)) (μ : Fin t → ℕ) :
    IsConstantRankProfile F C μ ↔ ∀ c ∈ C, c ≠ 0 → vecRankProfile F c = μ := Iff.rfl

theorem IsConstantRankProfile.isOneWeight {C : Submodule E (VecSumRank E n)} {μ : Fin t → ℕ}
    (h : IsConstantRankProfile F C μ) : IsOneWeight F C (∑ i : Fin t, μ i) := fun c hc hc0 ↦ by
  rw [← sum_vecRankProfile (F := F) c, h c hc hc0]

private theorem vecRank_le_hammingNorm [DecidableEq E] {n₀ : ℕ} (v : Fin n₀ → E) :
    vecRank F v ≤ hammingNorm v := by
  classical
  rw [vecRank_def, TauCeti.hammingNorm_eq_ncard_support]
  have hspan : Submodule.span F (Set.range v) = Submodule.span F (v '' Function.support v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
    rintro _ ⟨i, rfl⟩
    by_cases hi : v i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i, hi, rfl⟩
  rw [hspan]
  exact (finrank_span_le_card (R := F) (v '' Function.support v)).trans
    (by rw [← Set.ncard_eq_toFinset_card']; exact Set.ncard_image_le (Set.toFinite _))

theorem vecSumRankWeight_le_hammingNorm_vecFlatEquiv [DecidableEq E] (x : VecSumRank E n) :
    vecSumRankWeight F x ≤ hammingNorm (vecFlatEquiv x) := by
  classical
  rw [vecSumRankWeight_def, hammingNorm, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  convert vecRank_le_hammingNorm (F := F) (x i) using 1
  rw [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : x i j = 0 <;> simp [h]

/-- **Singleton bound for sum-rank codes** (`th:Singletonbound`): $\dim_E C + d(C) \le N + 1$. -/
theorem finrank_add_vecCodeMinDist_le {C : Submodule E (VecSumRank E n)}
    (hC : 1 ≤ Module.finrank E C) :
    Module.finrank E C + vecCodeMinDist F C ≤ (∑ i : Fin t, n i) + 1 := by
  classical
  have hne : C ≠ ⊥ := fun hbot ↦ by simp [hbot] at hC
  have hfne : flatCode C ≠ ⊥ := fun hbot ↦ hne (flatCode_injective (by simpa [flatCode] using hbot))
  have hfadd : (flatCode C).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hfne (Submodule.toAddSubgroup_injective h)
  obtain ⟨y, hyC, hy0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hfadd
  have hxC : vecFlatEquiv.symm y ∈ C := mem_flatCode_iff.mp hyC
  have hx0 : vecFlatEquiv.symm y ≠ 0 := fun h0 ↦ hy0 (by simpa using congrArg vecFlatEquiv h0)
  have hle_wt : vecCodeMinDist F C ≤ hammingNorm y := (vecCodeMinDist_le hxC hx0).trans
    (by simpa using vecSumRankWeight_le_hammingNorm_vecFlatEquiv (F := F) (vecFlatEquiv.symm y))
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hfne
  rw [finrank_flatCode, Fintype.card_sigma, ← Submodule.coe_toAddSubgroup] at hsing
  simp only [Fintype.card_fin] at hsing; rw [← hwt] at hsing; omega

/-- **Singleton bound for sum-rank codes** (`th:Singletonbound`): $d(C) \le N - \dim_E C + 1$. -/
theorem singleton_bound_sumRank {C : Submodule E (VecSumRank E n)}
    (hC : 1 ≤ Module.finrank E C) :
    vecCodeMinDist F C ≤ (∑ i : Fin t, n i) - Module.finrank E C + 1 := by
  have hle : Module.finrank E C ≤ ∑ i : Fin t, n i := by
    have h := Submodule.finrank_le (flatCode C)
    rw [finrank_flatCode, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at h
    simpa only [Fintype.card_fin] using h
  have hbound := finrank_add_vecCodeMinDist_le (F := F) hC; omega

end VectorSumRank

end Papers.arxiv_2112_04989
