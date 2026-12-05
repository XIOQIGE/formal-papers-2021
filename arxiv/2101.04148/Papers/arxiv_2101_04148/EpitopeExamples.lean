module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs
public import Papers.arxiv_2101_04148.Reconstruction
import Mathlib.Tactic.IntervalCases

/-!
# Epitopes, Permutation Essential Sets, and Reconstruction Examples

Formalizes the epitope definitions and examples, permutation ranked essential sets and
Grassmannian/bigrassmannian characterizations, and generalized polyomino reconstruction examples
of Richard A. Brualdi and Geir Dahl, *Convex $(0,1)$-Matrices and Their Epitopes*
(`arXiv:2101.04148v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_04148.IsEpitopeOn`, `Papers.arxiv_2101_04148.IsEpitope`,
  `Papers.arxiv_2101_04148.allButOne_ones_unique_of_mem_zeroOneClass`,
  `Papers.arxiv_2101_04148.allButTwo_ones_not_epitope`: epitopes on Ryser classes
  $\mathcal{A}(R, S)$.
* `Papers.arxiv_2101_04148.rankedEssentialSet_injOn_permMatrix`,
  `Papers.arxiv_2101_04148.permP`, `Papers.arxiv_2101_04148.rankedEssentialSet_permP`,
  `Papers.arxiv_2101_04148.mem_diagram_permMatrix_iff`,
  `Papers.arxiv_2101_04148.image_fst_essentialSet_permMatrix`,
  `Papers.arxiv_2101_04148.image_snd_essentialSet_permMatrix`,
  `Papers.arxiv_2101_04148.essentialSet_permMatrix_eq_empty_iff`,
  `Papers.arxiv_2101_04148.isGrassmannian_iff_rowLinear_essentialSet`,
  `Papers.arxiv_2101_04148.isBigrassmannian_iff_card_essentialSet_eq_one`,
  `Papers.arxiv_2101_04148.exOnePerm`, `Papers.arxiv_2101_04148.exBigrasPerm`: Fulton's
  ranked essential set, `[EL96]` Grassmannian and `[Kobayashi10]` bigrassmannian criteria,
  `\ref{eq:P}`, and `\ref{ex:one}`.
* `Papers.arxiv_2101_04148.exConvexConstrA`, `Papers.arxiv_2101_04148.exConvexConstrB`,
  `Papers.arxiv_2101_04148.exAlgorithmA`,
  `Papers.arxiv_2101_04148.empty_essentialSet_not_unique_without_lineSums`: generalized
  polyomino examples `\ref{ex:convexconstr}`, `\ref{ex:algorithm}`, and the Section 2 remark on
  requiring line sums.

## Source correspondence & formalization notes

Corresponds to Section 1 (`L157–224`, `\ref{eq:P}`, `\ref{ex:one}`) and Section 2
(`\ref{ex:convexconstr}` at `L397–458`, `\ref{ex:algorithm}` at `L511–644`, and `L647–648`) of
`main.tex` (`arXiv:2101.04148v1`). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 1. Epitopes on Ryser classes -/

/-- A function `f` is an *epitope on* a matrix class `C` if `f` is injective on `C`, i.e., `f A`
uniquely determines `A ∈ C`. -/
@[expose] def IsEpitopeOn {α : Type*} (C : Set (Matrix (Fin m) (Fin n) ℕ))
    (f : Matrix (Fin m) (Fin n) ℕ → α) : Prop :=
  Set.InjOn f C

lemma isEpitopeOn_def {α : Type*} (C : Set (Matrix (Fin m) (Fin n) ℕ))
    (f : Matrix (Fin m) (Fin n) ℕ → α) : IsEpitopeOn C f = Set.InjOn f C := rfl

@[simp] lemma isEpitopeOn_iff {α : Type*} (C : Set (Matrix (Fin m) (Fin n) ℕ))
    (f : Matrix (Fin m) (Fin n) ℕ → α) : IsEpitopeOn C f ↔ Set.InjOn f C := Iff.rfl

/-- A function `f` is an *epitope* of the Ryser class $\mathcal{A}(R, S)$ if `f` uniquely
determines every matrix in $\mathcal{A}(R, S)$. -/
@[expose] def IsEpitope {α : Type*} (R : Fin m → ℕ) (S : Fin n → ℕ)
    (f : Matrix (Fin m) (Fin n) ℕ → α) : Prop :=
  Set.InjOn f (zeroOneClass R S)

lemma isEpitope_def {α : Type*} (R : Fin m → ℕ) (S : Fin n → ℕ)
    (f : Matrix (Fin m) (Fin n) ℕ → α) :
    IsEpitope R S f = Set.InjOn f (zeroOneClass R S) := rfl

@[simp] lemma isEpitope_iff {α : Type*} (R : Fin m → ℕ) (S : Fin n → ℕ)
    (f : Matrix (Fin m) (Fin n) ℕ → α) :
    IsEpitope R S f ↔ Set.InjOn f (zeroOneClass R S) := Iff.rfl

private lemma exists_one_ne_of_card_filter_eq {α : Type*} [Fintype α] {f g : α → ℕ}
    (hcard : (univ.filter fun x ↦ g x = 1).card = (univ.filter fun x ↦ f x = 1).card)
    {x₀ : α} (hf0 : f x₀ = 1) (hg0 : g x₀ ≠ 1) : ∃ y : α, g y = 1 ∧ f y ≠ 1 := by
  classical
  by_contra hnone; push Not at hnone
  have hss : (univ.filter fun x ↦ g x = 1) ⊂ (univ.filter fun x ↦ f x = 1) := by
    rw [ssubset_iff_of_subset]
    · exact ⟨x₀, mem_filter.mpr ⟨mem_univ _, hf0⟩, fun h ↦ hg0 (mem_filter.mp h).2⟩
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _, hnone x (mem_filter.mp hx).2⟩
  exact lt_irrefl _ (hcard ▸ card_lt_card hss)

private lemma entry_eq_one_imp_of_allButOne {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S) (hB : B ∈ zeroOneClass R S)
    {K : Finset (Fin m × Fin n)} (hK : ∀ p ∈ K, A p.1 p.2 = 1 ∧ B p.1 p.2 = 1)
    (hcard : (∑ i, R i) - 1 ≤ K.card) {i : Fin m} {j : Fin n} (hAij : A i j = 1) :
    B i j = 1 := by
  rcases hA with ⟨hA01, hAR, hAS⟩; rcases hB with ⟨hB01, hBR, hBS⟩
  by_contra hBne
  have hrow_card : (univ.filter fun c : Fin n ↦ B i c = 1).card =
      (univ.filter fun c : Fin n ↦ A i c = 1).card := by
    rw [← rowSum_eq_card_filter hB01, ← rowSum_eq_card_filter hA01, hBR, hAR]
  have hcol_card : (univ.filter fun r : Fin m ↦ B r j = 1).card =
      (univ.filter fun r : Fin m ↦ A r j = 1).card := by
    rw [← colSum_eq_card_filter hB01, ← colSum_eq_card_filter hA01, hBS, hAS]
  obtain ⟨j', hBj', hAj'⟩ := exists_one_ne_of_card_filter_eq hrow_card hAij hBne
  obtain ⟨i', hBi', hAi'⟩ := exists_one_ne_of_card_filter_eq hcol_card hAij hBne
  let SB : Finset (Fin m × Fin n) := univ.filter fun p ↦ B p.1 p.2 = 1
  have hSB_card : SB.card = ∑ r : Fin m, R r := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [← hBR, Matrix.rowSum_apply]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun c _ ↦ ?_
    rcases hB01 r c with h | h <;> simp [h]
  have hsdiff_le : (SB \ K).card ≤ 1 := by
    rw [card_sdiff_of_subset (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (hK p hp).2⟩), hSB_card]
    omega
  have h1mem : (i, j') ∈ SB \ K :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hBj'⟩, fun hm ↦ hAj' (hK (i, j') hm).1⟩
  have h2mem : (i', j) ∈ SB \ K :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hBi'⟩, fun hm ↦ hAi' (hK (i', j) hm).1⟩
  have hj_eq : j' = j := (Prod.ext_iff.mp (Finset.card_le_one.mp hsdiff_le _ h1mem _ h2mem)).2
  exact hBne (hj_eq ▸ hBj')

/-- The positions of all but one of the `1`s of a matrix in $\mathcal{A}(R, S)$ uniquely
determine that matrix. -/
theorem allButOne_ones_unique_of_mem_zeroOneClass {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hA : A ∈ zeroOneClass R S) (hB : B ∈ zeroOneClass R S)
    {K : Finset (Fin m × Fin n)} (hK : ∀ p ∈ K, A p.1 p.2 = 1 ∧ B p.1 p.2 = 1)
    (hcard : (∑ i, R i) - 1 ≤ K.card) : A = B := by
  ext i j
  by_cases hAij : A i j = 1
  · rw [hAij, entry_eq_one_imp_of_allButOne hA hB hK hcard hAij]
  · have hA0 : A i j = 0 := eq_zero_of_ne_one hA.1 hAij
    have hBne : B i j ≠ 1 := fun hBij ↦
      hAij (entry_eq_one_imp_of_allButOne hB hA (fun p hp ↦ (hK p hp).symm) hcard hBij)
    rw [hA0, eq_zero_of_ne_one hB.1 hBne]

/-- Knowing at least `(∑ i, R i) - 1` positions of `1`s is an epitope of $\mathcal{A}(R, S)$. -/
theorem allButOne_ones_epitope {R : Fin m → ℕ} {S : Fin n → ℕ}
    (f : Matrix (Fin m) (Fin n) ℕ → Finset (Fin m × Fin n))
    (hf : ∀ A ∈ zeroOneClass R S,
      (∀ p ∈ f A, A p.1 p.2 = 1) ∧ (∑ i, R i) - 1 ≤ (f A).card) :
    IsEpitope R S f := fun A hA B hB hfab ↦
  allButOne_ones_unique_of_mem_zeroOneClass hA hB (K := f A)
    (fun p hp ↦ ⟨(hf A hA).1 p hp, (hf B hB).1 p (hfab ▸ hp)⟩) (hf A hA).2

/-- Knowing the positions of all but two `1`s is not an epitope of $\mathcal{A}(R, S)$ in
general, as witnessed by `R = S = ![1, 1]` and the `2 × 2` matrices `I₂` and `swap₂`. -/
theorem allButTwo_ones_not_epitope :
    let R : Fin 2 → ℕ := ![1, 1]
    let S : Fin 2 → ℕ := ![1, 1]
    let I₂ : Matrix (Fin 2) (Fin 2) ℕ := !![1, 0; 0, 1]
    let swap₂ : Matrix (Fin 2) (Fin 2) ℕ := !![0, 1; 1, 0]
    I₂ ∈ zeroOneClass R S ∧ swap₂ ∈ zeroOneClass R S ∧ I₂ ≠ swap₂ ∧
      (∅ : Finset (Fin 2 × Fin 2)).card = (∑ i, R i) - 2 ∧
      (∀ p ∈ (∅ : Finset (Fin 2 × Fin 2)), I₂ p.1 p.2 = 1 ∧ swap₂ p.1 p.2 = 1) ∧
      ∀ f : Matrix (Fin 2) (Fin 2) ℕ → Finset (Fin 2 × Fin 2),
        (∀ M ∈ zeroOneClass R S, (f M).card ≤ (∑ i, R i) - 2) → ¬ IsEpitope R S f := by
  intro R S I₂ swap₂
  have hI : I₂ ∈ zeroOneClass R S := ⟨by decide, by ext i; fin_cases i <;> decide,
    by ext j; fin_cases j <;> decide⟩
  have hSw : swap₂ ∈ zeroOneClass R S := ⟨by decide, by ext i; fin_cases i <;> decide,
    by ext j; fin_cases j <;> decide⟩
  have hne : I₂ ≠ swap₂ := by decide
  have hsum : (∑ i, R i) - 2 = 0 := by decide
  refine ⟨hI, hSw, hne, by rw [card_empty, hsum], by simp, fun f hf hepi ↦ hne (hepi hI hSw ?_)⟩
  have hfI : f I₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hsum ▸ hf I₂ hI))
  have hfSw : f swap₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hsum ▸ hf swap₂ hSw))
  rw [hfI, hfSw]

/-! ### 2. Permutation matrices, Fulton's ranked essential set, and descendant theorems -/

/-- Every row sum of a permutation matrix is `1`. -/
lemma rowSum_permMatrix (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (σ.permMatrix ℕ).rowSum i = 1 := by
  simp [Matrix.rowSum_apply]

/-- Every column sum of a permutation matrix is `1`. -/
lemma colSum_permMatrix (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (σ.permMatrix ℕ).colSum j = 1 := by
  rw [Matrix.colSum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    rw [Matrix.permMatrix_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (σ.eq_symm_apply.mpr h) hi
  · intro h; exact absurd (mem_univ _) h

/-- Every permutation matrix belongs to $\mathcal{A}(1, \dots, 1; 1, \dots, 1)$. -/
theorem permMatrix_mem_zeroOneClass (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℕ ∈ zeroOneClass (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1) :=
  ⟨Matrix.isZeroOneValued_permMatrix σ, funext (rowSum_permMatrix σ),
    funext (colSum_permMatrix σ)⟩

/-- Every permutation matrix belongs to the convex class $\mathcal{C}_{n,n}(1, \dots, 1)$. -/
theorem permMatrix_mem_convexClass (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℕ ∈ convexClass (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1) :=
  ⟨isConvex_permMatrix σ, funext (rowSum_permMatrix σ), funext (colSum_permMatrix σ)⟩

private lemma existsUnique_of_card_filter_eq_one {α : Type*} [Fintype α]
    {p : α → Prop} [DecidablePred p] (hc : (univ.filter p).card = 1) : ∃! x : α, p x := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  exact ⟨x, (mem_filter.mp (hx ▸ mem_singleton_self x)).2,
    fun y hy ↦ mem_singleton.mp (hx ▸ mem_filter.mpr ⟨mem_univ _, hy⟩)⟩

/-- The Ryser class $\mathcal{A}(1, \dots, 1; 1, \dots, 1)$ equals the set of `n × n`
permutation matrices. -/
theorem zeroOneClass_allOnes_eq_permMatrices (n : ℕ) :
    zeroOneClass (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1) =
      {P : Matrix (Fin n) (Fin n) ℕ | ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℕ} := by
  ext P
  refine ⟨fun ⟨h01, hR, hS⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ permMatrix_mem_zeroOneClass σ⟩
  exact (Matrix.isPermutationMatrix_iff_isZeroOneValued_and_existsUnique P).mpr
    ⟨h01, fun i ↦ existsUnique_of_card_filter_eq_one (by rw [← rowSum_eq_card_filter h01, hR]),
      fun j ↦ existsUnique_of_card_filter_eq_one (by rw [← colSum_eq_card_filter h01, hS])⟩

/-- Fulton's theorem (`\cite{Fulton92}`): the ranked essential set is injective on `n × n`
permutation matrices. -/
theorem rankedEssentialSet_injOn_permMatrix (n : ℕ) :
    Set.InjOn rankedEssentialSet
      {P : Matrix (Fin n) (Fin n) ℕ | ∃ σ : Equiv.Perm (Fin n), P = σ.permMatrix ℕ} := by
  intro P ⟨σ, hP⟩ Q ⟨τ, hQ⟩ hE
  exact rankedEssentialSet_injOn_convexClass (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1)
    (hP ▸ permMatrix_mem_convexClass σ) (hQ ▸ permMatrix_mem_convexClass τ) hE

/-- The ranked essential set is an epitope of the permutation class
$\mathcal{A}((1,\dots,1), (1,\dots,1))$. -/
theorem rankedEssentialSet_epitope_perm (n : ℕ) :
    IsEpitope (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ 1) rankedEssentialSet := by
  rw [isEpitope_iff, zeroOneClass_allOnes_eq_permMatrices]
  exact rankedEssentialSet_injOn_permMatrix n

/-- Permutation `P` from `\ref{eq:P}` (`(2,5,1,4,6,3)` in 1-based notation). -/
@[expose] def permP : Equiv.Perm (Fin 6) where
  toFun := ![1, 4, 0, 3, 5, 2]
  invFun := ![2, 0, 5, 3, 1, 4]
  left_inv := by decide
  right_inv := by decide

@[simp] lemma permP_apply (i : Fin 6) : permP i = ![1, 4, 0, 3, 5, 2] i := rfl

/-- Ranked essential set verification for `\ref{eq:P}`: `{(2,1;0), (2,4;1), (5,3;2)}` in
1-based coordinates, i.e., `{(1,0,0), (1,3,1), (4,2,2)}` in 0-based `Fin 6`. -/
theorem rankedEssentialSet_permP :
    rankedEssentialSet (permP.permMatrix ℕ) = {(1, 0, 0), (1, 3, 1), (4, 2, 2)} := by
  have hess : essentialSet (permP.permMatrix ℕ) = {(1, 0), (1, 3), (4, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  rw [rankedEssentialSet_def, hess]
  decide

/-- Characterization of the diagram of a permutation matrix `σ.permMatrix ℕ`. -/
theorem mem_diagram_permMatrix_iff (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ diagram (σ.permMatrix ℕ) ↔ j < σ i ∧ i < σ⁻¹ j := by
  rw [mem_diagram_iff, inDiagram_iff]
  simp only [Matrix.permMatrix_apply]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨lt_of_not_ge fun hle ↦ hrow (σ i) hle (by simp),
      lt_of_not_ge fun hle ↦ hcol (σ⁻¹ j) hle (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j' hj' hEq ↦ ?_, fun i' hi' hEq ↦ ?_⟩
    · split_ifs at hEq with heq
      exact absurd (heq ▸ hj') (not_le_of_gt h1)
    · split_ifs at hEq with heq
      have : i' = σ⁻¹ j := by simp [← heq]
      exact absurd (this ▸ hi') (not_le_of_gt h2)

/-- Exact characterization of the essential set of a permutation matrix `σ.permMatrix ℕ`. -/
theorem mem_essentialSet_permMatrix_iff (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ essentialSet (σ.permMatrix ℕ) ↔
      j < σ i ∧ i < σ⁻¹ j ∧
      (∃ hi : i.1 + 1 < n, σ ⟨i.1 + 1, hi⟩ ≤ j) ∧
      (∃ hj : j.1 + 1 < n, σ⁻¹ ⟨j.1 + 1, hj⟩ ≤ i) := by
  rw [mem_essentialSet_iff, inEssentialSet_iff]
  constructor
  · rintro ⟨hdiag, hdown, hright⟩
    obtain ⟨hjσ, hiσ⟩ := (mem_diagram_permMatrix_iff σ i j).mp (mem_diagram_iff.mpr hdiag)
    have hi1 : i.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hiσ) (σ⁻¹ j).isLt
    have hj1 : j.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hjσ) (σ i).isLt
    refine ⟨hjσ, hiσ, ⟨hi1, ?_⟩, ⟨hj1, ?_⟩⟩
    · have hnot := hdown hi1
      rw [← mem_diagram_iff, mem_diagram_permMatrix_iff, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hle
      · exact hle
      · have heq : (⟨i.1 + 1, hi1⟩ : Fin n) = σ⁻¹ j :=
          le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hiσ)) hle
        exact le_of_eq (by simp [heq])
    · have hnot := hright hj1
      rw [← mem_diagram_iff, mem_diagram_permMatrix_iff, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hle
      · have heq : (⟨j.1 + 1, hj1⟩ : Fin n) = σ i :=
          le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hjσ)) hle
        exact le_of_eq (by simp [heq])
      · exact hle
  · rintro ⟨hjσ, hiσ, ⟨hi1, hsi⟩, ⟨hj1, hsj⟩⟩
    refine ⟨mem_diagram_iff.mp ((mem_diagram_permMatrix_iff σ i j).mpr ⟨hjσ, hiσ⟩), ?_, ?_⟩
    · intro h hi_diag
      rw [← mem_diagram_iff, mem_diagram_permMatrix_iff] at hi_diag
      exact not_le_of_gt hi_diag.1 hsi
    · intro h hj_diag
      rw [← mem_diagram_iff, mem_diagram_permMatrix_iff] at hj_diag
      exact not_le_of_gt hj_diag.2 hsj

/-- The first projection of `essentialSet (σ.permMatrix ℕ)` is the descent set of `σ`. -/
theorem image_fst_essentialSet_permMatrix (σ : Equiv.Perm (Fin n)) :
    (essentialSet (σ.permMatrix ℕ)).image Prod.fst = univ.filter (hasDescent σ) := by
  ext i
  simp only [mem_image, Prod.exists, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, j, ha, rfl⟩
    obtain ⟨hjσ, _, ⟨hi1, hsi⟩, _⟩ := (mem_essentialSet_permMatrix_iff σ a j).mp ha
    exact ⟨hi1, lt_of_le_of_lt hsi hjσ⟩
  · rintro ⟨hi1, hdesc⟩
    let S : Finset (Fin n) := univ.filter fun j : Fin n ↦
      σ ⟨i.1 + 1, hi1⟩ ≤ j ∧ j < σ i ∧ i < σ⁻¹ j
    have hmem0 : σ ⟨i.1 + 1, hi1⟩ ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, le_rfl, hdesc, ?_⟩
      simpa using Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    have hSne : S.Nonempty := ⟨_, hmem0⟩
    let j := S.max' hSne
    have hjS : σ ⟨i.1 + 1, hi1⟩ ≤ j ∧ j < σ i ∧ i < σ⁻¹ j :=
      (mem_filter.mp (S.max'_mem hSne)).2
    have hj1 : j.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hjS.2.1) (σ i).isLt
    let j' : Fin n := ⟨j.1 + 1, hj1⟩
    have hjlt : j < j' := Fin.lt_def.mpr (Nat.lt_succ_self j.1)
    have hsj : σ⁻¹ j' ≤ i := by
      by_contra hlt; rw [not_le] at hlt
      have hj'le : j' ≤ σ i := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hjS.2.1)
      rcases lt_or_eq_of_le hj'le with hj'lt | hj'eq
      · have hj'mem : j' ∈ S := mem_filter.mpr ⟨mem_univ _, hjS.1.trans hjlt.le, hj'lt, hlt⟩
        exact not_le_of_gt hjlt (S.le_max' j' hj'mem)
      · rw [hj'eq] at hlt
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hlt
        exact lt_irrefl _ hlt
    refine ⟨i, j, (mem_essentialSet_permMatrix_iff σ i j).mpr
      ⟨hjS.2.1, hjS.2.2, ⟨hi1, hjS.1⟩, ⟨hj1, hsj⟩⟩, rfl⟩

private lemma permMatrix_inv_eq_transpose (σ : Equiv.Perm (Fin n)) :
    σ⁻¹.permMatrix ℕ = (σ.permMatrix ℕ)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.permMatrix_apply, Matrix.permMatrix_apply,
    Equiv.Perm.inv_def]
  have hiff : σ.symm i = j ↔ σ j = i := by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [hiff]

private lemma mem_essentialSet_transpose_iff {A : Matrix (Fin m) (Fin n) ℕ}
    (j : Fin n) (i : Fin m) :
    (j, i) ∈ essentialSet Aᵀ ↔ (i, j) ∈ essentialSet A := by
  have hdiag : ∀ (r : Fin m) (c : Fin n), inDiagram Aᵀ (c, r) ↔ inDiagram A (r, c) := fun r c ↦ by
    simp only [inDiagram_iff, Matrix.transpose_apply]; exact and_comm
  simp only [mem_essentialSet_iff, inEssentialSet_iff, hdiag]; tauto

/-- The second projection of `essentialSet (σ.permMatrix ℕ)` is the descent set of `σ⁻¹`. -/
theorem image_snd_essentialSet_permMatrix (σ : Equiv.Perm (Fin n)) :
    (essentialSet (σ.permMatrix ℕ)).image Prod.snd = univ.filter (hasDescent σ⁻¹) := by
  rw [← image_fst_essentialSet_permMatrix σ⁻¹, permMatrix_inv_eq_transpose]
  ext j; simp only [mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hab, hj⟩ ↦ ⟨b, a, (mem_essentialSet_transpose_iff b a).mpr hab, hj⟩,
    fun ⟨a, b, hab, hj⟩ ↦ ⟨b, a, (mem_essentialSet_transpose_iff a b).mp hab, hj⟩⟩

private lemma perm_eq_one_of_forall_not_hasDescent {σ : Equiv.Perm (Fin n)}
    (h : ∀ i : Fin n, ¬ hasDescent σ i) : σ = 1 := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 < n), σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := by
    intro k hk
    have hnot := mt (fun hlt ↦ ⟨hk, hlt⟩) (h ⟨k, by omega⟩)
    rw [not_lt] at hnot
    exact lt_of_le_of_ne hnot fun heq ↦ by
      have hval := congrArg Fin.val (σ.injective heq); dsimp at hval; omega
  have hmono : StrictMono σ := fun a b hab ↦ by
    have hind : ∀ (d : ℕ) (hd : a.1 + d + 1 < n), σ a < σ ⟨a.1 + d + 1, hd⟩ := fun d ↦ by
      induction d with
      | zero => intro hd; simpa using hstep a.1 hd
      | succ d ih => intro hd; exact (ih (by omega)).trans (hstep (a.1 + d + 1) hd)
    obtain ⟨d, hd⟩ : ∃ d, a.1 + d + 1 = b.1 := ⟨b.1 - a.1 - 1, by omega⟩
    rw [show b = ⟨a.1 + d + 1, hd ▸ b.isLt⟩ from Fin.ext hd.symm]
    exact hind d (hd ▸ b.isLt)
  have hle : ∀ τ : Equiv.Perm (Fin n), StrictMono τ → ∀ i : Fin n, i ≤ τ i := fun τ hτ i ↦ by
    have hval : ∀ (k : ℕ) (hk : k < n), k ≤ (τ ⟨k, hk⟩).1 := fun k ↦ by
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hτ (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)))
    exact Fin.le_iff_val_le_val.mpr (hval i.1 i.isLt)
  have hmono_symm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hle'; rw [not_lt] at hle'
    exact not_le_of_gt hab (by simpa using hmono.monotone hle')
  ext i
  exact le_antisymm (by simpa using hle σ.symm hmono_symm (σ i)) (hle σ hmono i)

/-- The identity permutation is the unique permutation whose essential set is empty (`L199`). -/
theorem essentialSet_permMatrix_eq_empty_iff (σ : Equiv.Perm (Fin n)) :
    essentialSet (σ.permMatrix ℕ) = ∅ ↔ σ = 1 := by
  rw [← image_eq_empty (f := Prod.fst), image_fst_essentialSet_permMatrix, filter_eq_empty_iff]
  refine ⟨fun h ↦ perm_eq_one_of_forall_not_hasDescent fun i hi ↦ h (mem_univ i) hi, ?_⟩
  rintro rfl i _ ⟨hi, hlt⟩
  simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def] at hlt; omega

private lemma existsUnique_iff_filter_eq_singleton {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (∃! x : α, p x) ↔ ∃ x₀ : α, univ.filter p = {x₀} := by
  refine ⟨fun ⟨x₀, hx₀, huniq⟩ ↦ ⟨x₀, ?_⟩, fun ⟨x₀, hx₀⟩ ↦
    ⟨x₀, (mem_filter.mp (hx₀ ▸ mem_singleton_self x₀)).2,
      fun y hy ↦ mem_singleton.mp (hx₀ ▸ mem_filter.mpr ⟨mem_univ _, hy⟩)⟩⟩
  ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨huniq x, fun h ↦ h ▸ hx₀⟩

/-- Eriksson–Linusson (`[EL96]`, `L223`): a permutation is Grassmannian iff its essential set is
nonempty and row-linear (contained in a single row). -/
theorem isGrassmannian_iff_rowLinear_essentialSet (σ : Equiv.Perm (Fin n)) :
    IsGrassmannian σ ↔
      (essentialSet (σ.permMatrix ℕ)).Nonempty ∧
        ∃ i₀ : Fin n, ∀ p ∈ essentialSet (σ.permMatrix ℕ), p.1 = i₀ := by
  rw [isGrassmannian_def, existsUnique_iff_filter_eq_singleton,
    ← image_fst_essentialSet_permMatrix]
  constructor
  · rintro ⟨i₀, hi₀⟩
    have hne : ((essentialSet (σ.permMatrix ℕ)).image Prod.fst).Nonempty := by
      rw [hi₀]; exact singleton_nonempty i₀
    exact ⟨image_nonempty.mp hne, i₀, fun p hp ↦
      mem_singleton.mp (hi₀ ▸ mem_image_of_mem Prod.fst hp)⟩
  · rintro ⟨hne, i₀, hrow⟩
    refine ⟨i₀, eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne.image Prod.fst, fun j hj ↦ ?_⟩⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj; exact hrow p hp

/-- Kobayashi (`[Kobayashi10]`, `L223`): a permutation is bigrassmannian iff its essential set has
cardinality `1`. -/
theorem isBigrassmannian_iff_card_essentialSet_eq_one (σ : Equiv.Perm (Fin n)) :
    IsBigrassmannian σ ↔ (essentialSet (σ.permMatrix ℕ)).card = 1 := by
  rw [isBigrassmannian_def, isGrassmannian_iff_rowLinear_essentialSet, isGrassmannian_def,
    existsUnique_iff_filter_eq_singleton, ← image_snd_essentialSet_permMatrix]
  constructor
  · rintro ⟨⟨hne, i₀, hrow⟩, ⟨j₀, hj₀⟩⟩
    have hess : essentialSet (σ.permMatrix ℕ) = {(i₀, j₀)} := by
      refine eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun p hp ↦ Prod.ext (hrow p hp) ?_⟩
      exact mem_singleton.mp (hj₀ ▸ mem_image_of_mem Prod.snd hp)
    rw [hess, card_singleton]
  · intro hcard
    obtain ⟨⟨i₀, j₀⟩, hess⟩ := Finset.card_eq_one.mp hcard
    refine ⟨⟨by rw [hess]; exact singleton_nonempty _, i₀, fun p hp ↦ ?_⟩,
      j₀, by rw [hess, image_singleton]⟩
    exact congrArg Prod.fst (mem_singleton.mp (hess ▸ hp))

/-- Grassmannian permutation from `\ref{ex:one}` (`(2,5,7,1,3,4,6,8)` in 1-based notation). -/
@[expose] def exOnePerm : Equiv.Perm (Fin 8) where
  toFun := ![1, 4, 6, 0, 2, 3, 5, 7]
  invFun := ![3, 0, 4, 5, 1, 6, 2, 7]
  left_inv := by decide
  right_inv := by decide

@[simp] lemma exOnePerm_apply (i : Fin 8) : exOnePerm i = ![1, 4, 6, 0, 2, 3, 5, 7] i := rfl

theorem isGrassmannian_exOnePerm : IsGrassmannian exOnePerm := by decide

theorem not_isBigrassmannian_exOnePerm : ¬ IsBigrassmannian exOnePerm := by decide

/-- Ranked essential set verification for `\ref{ex:one}`: `{(3,1;0), (3,4;1), (3,6;2)}` in
1-based coordinates, i.e., `{(2,0,0), (2,3,1), (2,5,2)}` in 0-based `Fin 8`. -/
theorem rankedEssentialSet_exOnePerm :
    rankedEssentialSet (exOnePerm.permMatrix ℕ) = {(2, 0, 0), (2, 3, 1), (2, 5, 2)} := by
  have hess : essentialSet (exOnePerm.permMatrix ℕ) = {(2, 0), (2, 3), (2, 5)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  rw [rankedEssentialSet_def, hess]
  decide

/-- Bigrassmannian permutation from `L202–203` (`(4,5,1,2,3)` in 1-based notation). -/
@[expose] def exBigrasPerm : Equiv.Perm (Fin 5) where
  toFun := ![3, 4, 0, 1, 2]
  invFun := ![2, 3, 4, 0, 1]
  left_inv := by decide
  right_inv := by decide

@[simp] lemma exBigrasPerm_apply (i : Fin 5) : exBigrasPerm i = ![3, 4, 0, 1, 2] i := rfl

theorem isBigrassmannian_exBigrasPerm : IsBigrassmannian exBigrasPerm := by decide

theorem card_essentialSet_exBigrasPerm :
    (essentialSet (exBigrasPerm.permMatrix ℕ)).card = 1 :=
  (isBigrassmannian_iff_card_essentialSet_eq_one exBigrasPerm).mp isBigrassmannian_exBigrasPerm

/-! ### 3. Generalized polyomino examples (`\ref{ex:convexconstr}`, `\ref{ex:algorithm}`) -/

private lemma isConvex_of_intervalBounds {A : Matrix (Fin m) (Fin n) ℕ}
    (rl rr : Fin m → ℕ) (cl cr : Fin n → ℕ) (hzo : A.IsZeroOneValued)
    (hrow : ∀ i : Fin m, ∀ j : Fin n, A i j = 1 ↔ rl i ≤ j.1 ∧ j.1 ≤ rr i)
    (hcol : ∀ j : Fin n, ∀ i : Fin m, A i j = 1 ↔ cl j ≤ i.1 ∧ i.1 ≤ cr j) :
    IsConvex A := by
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_)
    (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
  · exact (hrow i j₂).mpr ⟨le_trans ((hrow i j₁).mp h1).1 h12, le_trans h23 ((hrow i j₃).mp h3).2⟩
  · exact (hcol j i₂).mpr ⟨le_trans ((hcol j i₁).mp h1).1 h12, le_trans h23 ((hcol j i₃).mp h3).2⟩

private lemma isGenPolyomino_of_intervalBounds {A : Matrix (Fin m) (Fin n) ℕ}
    (rl rr : Fin m → ℕ) (cl cr : Fin n → ℕ) (hzo : A.IsZeroOneValued)
    (hrow : ∀ i : Fin m, ∀ j : Fin n, A i j = 1 ↔ rl i ≤ j.1 ∧ j.1 ≤ rr i)
    (hcol : ∀ j : Fin n, ∀ i : Fin m, A i j = 1 ↔ cl j ≤ i.1 ∧ i.1 ≤ cr j)
    (hno : HasNoZeroLines A) : IsGenPolyomino A :=
  ⟨isConvex_of_intervalBounds rl rr cl cr hzo hrow hcol, hno⟩

/-- First generalized polyomino (`6 × 5`) from `\ref{ex:convexconstr}` (`L399–406`). -/
@[expose] def exConvexConstrA : Matrix (Fin 6) (Fin 5) ℕ :=
  !![1, 1, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 0, 1, 1;
     0, 0, 0, 1, 0; 0, 0, 0, 1, 0; 0, 0, 1, 1, 0]

lemma exConvexConstrA_isGenPolyomino : IsGenPolyomino exConvexConstrA :=
  isGenPolyomino_of_intervalBounds
    ![0, 0, 3, 3, 3, 2] ![1, 1, 4, 3, 3, 3] ![0, 0, 5, 2, 2] ![1, 1, 5, 5, 2] (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> decide) (by decide)

lemma exConvexConstrA_rowSum : exConvexConstrA.rowSum = ![2, 2, 2, 1, 1, 2] := by
  ext i; fin_cases i <;> decide

lemma exConvexConstrA_colSum : exConvexConstrA.colSum = ![2, 2, 1, 4, 1] := by
  ext j; fin_cases j <;> decide

theorem exConvexConstrA_rankedEssentialSet :
    rankedEssentialSet exConvexConstrA = {(4, 2, 4)} := by
  have hess : essentialSet exConvexConstrA = {(4, 2)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  rw [rankedEssentialSet_def, hess]; decide

theorem exConvexConstrA_reconstruct :
    reconstructFromRankedEss ![2, 2, 2, 1, 1, 2] ![2, 2, 1, 4, 1] {(4, 2, 4)} =
      some exConvexConstrA := by
  rw [← exConvexConstrA_rowSum, ← exConvexConstrA_colSum, ← exConvexConstrA_rankedEssentialSet]
  exact reconstructFromRankedEss_eq exConvexConstrA_isGenPolyomino.1

/-- Second generalized polyomino (`7 × 7`) from `\ref{ex:convexconstr}` (`L437–445`). -/
@[expose] def exConvexConstrB : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 1, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 1, 1, 0; 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 1, 0, 0, 0]

lemma exConvexConstrB_isGenPolyomino : IsGenPolyomino exConvexConstrB :=
  isGenPolyomino_of_intervalBounds
    ![2, 2, 0, 5, 4, 3, 3] ![2, 2, 2, 6, 5, 4, 3]
    ![2, 2, 0, 5, 4, 3, 3] ![2, 2, 2, 6, 5, 4, 3] (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> decide) (by decide)

lemma exConvexConstrB_rowSum : exConvexConstrB.rowSum = ![1, 1, 3, 2, 2, 2, 1] := by
  ext i; fin_cases i <;> decide

lemma exConvexConstrB_colSum : exConvexConstrB.colSum = ![1, 1, 3, 2, 2, 2, 1] := by
  ext j; fin_cases j <;> decide

theorem exConvexConstrB_rankedEssentialSet :
    rankedEssentialSet exConvexConstrB = {(1, 1, 0), (3, 4, 5), (4, 3, 5)} := by
  have hess : essentialSet exConvexConstrB = {(1, 1), (3, 4), (4, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  rw [rankedEssentialSet_def, hess]; decide

theorem exConvexConstrB_reconstruct :
    reconstructFromRankedEss ![1, 1, 3, 2, 2, 2, 1] ![1, 1, 3, 2, 2, 2, 1]
      {(1, 1, 0), (3, 4, 5), (4, 3, 5)} = some exConvexConstrB := by
  nth_rw 1 [← exConvexConstrB_rowSum]
  rw [← exConvexConstrB_colSum, ← exConvexConstrB_rankedEssentialSet]
  exact reconstructFromRankedEss_eq exConvexConstrB_isGenPolyomino.1

/-- Generalized polyomino (`8 × 8`) from `\ref{ex:algorithm}` (`L512–520`). -/
@[expose] def exAlgorithmA : Matrix (Fin 8) (Fin 8) ℕ :=
  !![0, 0, 1, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 0, 1, 1, 1;
     0, 1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0, 0]

lemma exAlgorithmA_isGenPolyomino : IsGenPolyomino exAlgorithmA :=
  isGenPolyomino_of_intervalBounds
    ![2, 3, 3, 5, 4, 5, 1, 0] ![3, 3, 3, 5, 5, 7, 1, 1]
    ![7, 6, 0, 0, 4, 3, 5, 5] ![7, 7, 0, 2, 4, 5, 5, 5] (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    (fun j i ↦ by fin_cases j <;> fin_cases i <;> decide) (by decide)

lemma exAlgorithmA_rowSum : exAlgorithmA.rowSum = ![2, 1, 1, 1, 2, 3, 1, 2] := by
  ext i; fin_cases i <;> decide

lemma exAlgorithmA_colSum : exAlgorithmA.colSum = ![1, 2, 1, 3, 1, 3, 1, 1] := by
  ext j; fin_cases j <;> decide

theorem exAlgorithmA_rankedEssentialSet :
    rankedEssentialSet exAlgorithmA = {(3, 4, 4), (5, 1, 0), (6, 0, 0)} := by
  have hess : essentialSet exAlgorithmA = {(3, 4), (5, 1), (6, 0)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  rw [rankedEssentialSet_def, hess]; decide

theorem exAlgorithmA_reconstruct :
    reconstructFromRankedEss ![2, 1, 1, 1, 2, 3, 1, 2] ![1, 2, 1, 3, 1, 3, 1, 1]
      {(3, 4, 4), (5, 1, 0), (6, 0, 0)} = some exAlgorithmA := by
  rw [← exAlgorithmA_rowSum, ← exAlgorithmA_colSum, ← exAlgorithmA_rankedEssentialSet]
  exact reconstructFromRankedEss_eq exAlgorithmA_isGenPolyomino.1

theorem exAlgorithmA_steps :
    reconstructFromRankedEssSteps ![2, 1, 1, 1, 2, 3, 1, 2] ![1, 2, 1, 3, 1, 3, 1, 1]
      {(3, 4, 4), (5, 1, 0), (6, 0, 0)} ≤ 8 * 8 + 1 :=
  reconstructFromRankedEssSteps_le _ _ _

private lemma isConvex_firstRowOnes (r c : ℕ) :
    IsConvex (Matrix.of fun (i : Fin r) (_ : Fin c) ↦ if i.1 = 0 then 1 else 0) := by
  have h01 : (Matrix.of fun (i : Fin r) (_ : Fin c) ↦ if i.1 = 0 then 1 else 0).IsZeroOneValued :=
    fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  refine isConvex_mk h01 (fun i j₁ j₂ j₃ _ _ h1 _ ↦ ?_) (fun j i₁ i₂ i₃ _ h23 h1 h3 ↦ ?_)
  · simp only [Matrix.of_apply] at h1 ⊢; by_cases hi : i.1 = 0 <;> simp [hi] at h1 ⊢
  · simp only [Matrix.of_apply] at h1 h3 ⊢
    by_cases hi1 : i₁.1 = 0 <;> simp [hi1] at h1
    by_cases hi3 : i₃.1 = 0 <;> simp [hi3] at h3
    have hi23 : i₂.1 ≤ i₃.1 := h23
    simp [Nat.eq_zero_of_le_zero (hi3 ▸ hi23)]

/-- Remark (`L647–648`): without fixed row and column sums, the ranked essential set alone does
not determine a convex `(0,1)`-matrix; for any `m, n ≥ 2`, the first-row-all-ones matrix and
first-column-all-ones matrix are distinct convex matrices with empty essential set and empty
ranked essential set (and differing line sums). -/
theorem empty_essentialSet_not_unique_without_lineSums {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let A : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let B : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
    IsConvex A ∧ IsConvex B ∧ A ≠ B ∧
      essentialSet A = ∅ ∧ essentialSet B = ∅ ∧
      rankedEssentialSet A = ∅ ∧ rankedEssentialSet B = ∅ ∧
      A.rowSum ≠ B.rowSum ∧ A.colSum ≠ B.colSum := by
  intro A B
  have hCA : IsConvex A := isConvex_firstRowOnes m n
  have hCB : IsConvex B := (isConvex_transpose_iff B).mp (isConvex_firstRowOnes n m)
  have hne : A ≠ B := fun h ↦ by
    have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [A, B] at h01
  have heA : essentialSet A = ∅ := by
    ext p; simp only [mem_essentialSet_iff, inEssentialSet_iff, inDiagram_iff, notMem_empty,
      iff_false]; rintro ⟨⟨_, hcol⟩, _⟩; exact hcol ⟨0, by omega⟩ (Nat.zero_le _) (by simp [A])
  have heB : essentialSet B = ∅ := by
    ext p; simp only [mem_essentialSet_iff, inEssentialSet_iff, inDiagram_iff, notMem_empty,
      iff_false]; rintro ⟨⟨hrow, _⟩, _⟩; exact hrow ⟨0, by omega⟩ (Nat.zero_le _) (by simp [B])
  have hrow_ne : A.rowSum ≠ B.rowSum := fun h ↦ by
    have h1 := congrFun h ⟨1, by omega⟩
    have hA1 : A.rowSum ⟨1, by omega⟩ = 0 := by simp [Matrix.rowSum_apply, A]
    have hB1 : B.rowSum ⟨1, by omega⟩ = 1 := by
      simp only [Matrix.rowSum_apply, B, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨0, by omega⟩] <;>
        [simp; (intro j _ hj; simp [show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]);
          (intro h0; exact absurd (mem_univ _) h0)]
    omega
  have hcol_ne : A.colSum ≠ B.colSum := fun h ↦ by
    have h1 := congrFun h ⟨1, by omega⟩
    have hB1 : B.colSum ⟨1, by omega⟩ = 0 := by simp [Matrix.colSum_apply, B]
    have hA1 : A.colSum ⟨1, by omega⟩ = 1 := by
      simp only [Matrix.colSum_apply, A, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨0, by omega⟩] <;>
        [simp; (intro i _ hi; simp [show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]);
          (intro h0; exact absurd (mem_univ _) h0)]
    omega
  refine ⟨hCA, hCB, hne, heA, heB, by simp [rankedEssentialSet_def, heA],
    by simp [rankedEssentialSet_def, heB], hrow_ne, hcol_ne⟩

/-- Concrete `2 × 2` instance of `empty_essentialSet_not_unique_without_lineSums`. -/
theorem empty_essentialSet_not_unique_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℕ := !![1, 0; 1, 0]
    IsConvex A ∧ IsConvex B ∧ A ≠ B ∧
      essentialSet A = ∅ ∧ essentialSet B = ∅ ∧
      rankedEssentialSet A = ∅ ∧ rankedEssentialSet B = ∅ ∧
      A.rowSum ≠ B.rowSum ∧ A.colSum ≠ B.colSum := by
  decide

end Papers.arxiv_2101_04148
