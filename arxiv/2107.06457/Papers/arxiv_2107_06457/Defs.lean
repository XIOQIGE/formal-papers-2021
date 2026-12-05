module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Dirichlet Series and Standard Convolutions

Defines finite and infinite weighted Dirichlet series, zeta generating functions,
and $n$-fold standard convolutions for `arXiv:2107.06457`.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

/-! ### Finite-set Dirichlet series, generating functions, and standard convolutions -/

/-- Finite-set weighted Dirichlet sum `∑ n ∈ S, a n / x n ^ N`. -/
def dirichletFiniteSum {ι K : Type*} [Field K] (S : Finset ι) (x a : ι → K) (N : ℕ) : K :=
  ∑ n ∈ S, a n / x n ^ N

/-- Unfolding lemma for `dirichletFiniteSum`. -/
theorem dirichletFiniteSum_def {ι K : Type*} [Field K] :
    @dirichletFiniteSum ι K _ = fun S x a N ↦ ∑ n ∈ S, a n / x n ^ N := by rfl

/-- Evaluation lemma for `dirichletFiniteSum`. -/
@[simp, grind =]
theorem dirichletFiniteSum_apply {ι K : Type*} [Field K] (S : Finset ι) (x a : ι → K) (N : ℕ) :
    dirichletFiniteSum S x a N = ∑ n ∈ S, a n / x n ^ N := by rfl

/-- Finite-set zeta generating function `∑ n ∈ S, a n * (z / (x n - z))`. -/
def zetaGenFunFinite {ι K : Type*} [Field K] (S : Finset ι) (x a : ι → K) (z : K) : K :=
  ∑ n ∈ S, a n * (z / (x n - z))

/-- Unfolding lemma for `zetaGenFunFinite`. -/
theorem zetaGenFunFinite_def {ι K : Type*} [Field K] :
    @zetaGenFunFinite ι K _ = fun S x a z ↦ ∑ n ∈ S, a n * (z / (x n - z)) := by rfl

/-- Evaluation lemma for `zetaGenFunFinite`. -/
@[simp, grind =]
theorem zetaGenFunFinite_apply {ι K : Type*} [Field K] (S : Finset ι) (x a : ι → K) (z : K) :
    zetaGenFunFinite S x a z = ∑ n ∈ S, a n * (z / (x n - z)) := by rfl

/-- Standard convolution `(f * g)(N + 1) = ∑ k ∈ Icc 1 N, f k * g (N + 1 - k)`. -/
def dirichletConv {K : Type*} [CommSemiring K] (f g : ℕ → K) (N : ℕ) : K :=
  ∑ k ∈ Finset.Icc 1 N, f k * g (N + 1 - k)

/-- Unfolding lemma for `dirichletConv`. -/
theorem dirichletConv_def {K : Type*} [CommSemiring K] :
    @dirichletConv K _ = fun f g N ↦ ∑ k ∈ Finset.Icc 1 N, f k * g (N + 1 - k) := by rfl

/-- Evaluation lemma for `dirichletConv`. -/
@[simp, grind =]
theorem dirichletConv_apply {K : Type*} [CommSemiring K] (f g : ℕ → K) (N : ℕ) :
    dirichletConv f g N = ∑ k ∈ Finset.Icc 1 N, f k * g (N + 1 - k) := by rfl

/-- Index set `{(k_1, ..., k_n) : 1 ≤ k_i ≤ N, ∑ i, k_i = N + 1}` for $n$-fold convolutions. -/
def convIndexSet (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 N).filter fun k ↦ ∑ i, k i = N + 1

/-- Membership characterization for `convIndexSet`. -/
@[simp]
theorem mem_convIndexSet {n N : ℕ} {k : Fin n → ℕ} :
    k ∈ convIndexSet n N ↔ (∀ i, 1 ≤ k i ∧ k i ≤ N) ∧ ∑ i, k i = N + 1 := by
  simp [convIndexSet]

/-- $n$-fold standard convolution evaluated at `N + 1`:
`∑ k ∈ convIndexSet n N, ∏ i, f i (k i)`. -/
def iteratedDirichletConv {K : Type*} [CommSemiring K] (n : ℕ) (f : Fin n → ℕ → K) (N : ℕ) : K :=
  ∑ k ∈ convIndexSet n N, ∏ i : Fin n, f i (k i)

/-- Unfolding lemma for `iteratedDirichletConv`. -/
theorem iteratedDirichletConv_def {K : Type*} [CommSemiring K] :
    @iteratedDirichletConv K _ = fun n f N ↦ ∑ k ∈ convIndexSet n N, ∏ i : Fin n, f i (k i) := by
  rfl

/-- Evaluation lemma for `iteratedDirichletConv`. -/
@[simp, grind =]
theorem iteratedDirichletConv_apply {K : Type*} [CommSemiring K] (n : ℕ) (f : Fin n → ℕ → K)
    (N : ℕ) :
    iteratedDirichletConv n f N = ∑ k ∈ convIndexSet n N, ∏ i : Fin n, f i (k i) := by rfl

section FiniteAlgebra

variable {K : Type*} [Field K]

/-- Commutativity of `dirichletConv`. -/
theorem dirichletConv_comm (f g : ℕ → K) (N : ℕ) :
    dirichletConv f g N = dirichletConv g f N := by
  simp only [dirichletConv_apply]
  refine Finset.sum_bij (fun k _ ↦ N + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨N + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [show N + 1 - (N + 1 - k) = k by omega, mul_comm]

/-- Left additivity of `dirichletConv`. -/
theorem dirichletConv_add_left (f₁ f₂ g : ℕ → K) (N : ℕ) :
    dirichletConv (f₁ + f₂) g N = dirichletConv f₁ g N + dirichletConv f₂ g N := by
  simp [dirichletConv_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `dirichletConv`. -/
theorem dirichletConv_add_right (f g₁ g₂ : ℕ → K) (N : ℕ) :
    dirichletConv f (g₁ + g₂) N = dirichletConv f g₁ N + dirichletConv f g₂ N := by
  simp [dirichletConv_apply, mul_add, Finset.sum_add_distrib]

/-- Finite-sum linearity of `dirichletConv` in the right factor. -/
theorem dirichletConv_sum_right {α : Type*} (s : Finset α) (f : ℕ → K) (g : α → ℕ → K) (N : ℕ) :
    dirichletConv f (fun m ↦ ∑ a ∈ s, g a m) N = ∑ a ∈ s, dirichletConv f (g a) N := by
  simp only [dirichletConv_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Two-fold convolution equals `dirichletConv`. -/
theorem iteratedDirichletConv_two (f : Fin 2 → ℕ → K) (N : ℕ) :
    iteratedDirichletConv 2 f N = dirichletConv (f 0) (f 1) N := by
  simp only [iteratedDirichletConv_apply, dirichletConv_apply]
  refine Finset.sum_bij (fun k _ ↦ k 0) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_convIndexSet] at hk
    exact Finset.mem_Icc.mpr (hk.1 0)
  · intro k₁ hk₁ k₂ hk₂ h
    rw [mem_convIndexSet] at hk₁ hk₂
    have hs₁ : k₁ 0 + k₁ 1 = N + 1 := by simpa [Fin.sum_univ_two] using hk₁.2
    have hs₂ : k₂ 0 + k₂ 1 = N + 1 := by simpa [Fin.sum_univ_two] using hk₂.2
    ext i
    fin_cases i <;> dsimp
    · exact h
    · omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨![m, N + 1 - m], mem_convIndexSet.mpr ⟨fun i ↦ ?_, ?_⟩, rfl⟩
    · fin_cases i <;> dsimp <;> omega
    · simp [Fin.sum_univ_two]; omega
  · intro k hk
    rw [mem_convIndexSet] at hk
    have hs : k 0 + k 1 = N + 1 := by simpa [Fin.sum_univ_two] using hk.2
    rw [Fin.prod_univ_two, show N + 1 - k 0 = k 1 by omega]

/-- Inductive decomposition of `iteratedDirichletConv (n + 1)` via `dirichletConv` for `2 ≤ n`. -/
theorem iteratedDirichletConv_succ {n : ℕ} (hn : 2 ≤ n) (f : Fin (n + 1) → ℕ → K) (N : ℕ) :
    iteratedDirichletConv (n + 1) f N =
      dirichletConv (f (Fin.last n))
        (fun m ↦ if m = 0 then 0 else
          iteratedDirichletConv n (fun i ↦ f i.castSucc) (m - 1)) N := by
  simp only [iteratedDirichletConv_apply]
  let g : (Σ _ : ℕ, Fin n → ℕ) → Fin (n + 1) → ℕ := fun p ↦ Fin.snoc p.2 (N + 1 - p.1)
  have hsum :
      ∑ m ∈ Finset.Icc 1 N,
        (if m = 0 then 0 else ∑ k ∈ convIndexSet n (m - 1), ∏ i, f i.castSucc (k i)) *
          f (Fin.last n) (N + 1 - m) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun m ↦ convIndexSet n (m - 1)),
        ∏ i : Fin (n + 1), f i (g p i) := by
    have h1 :
        ∑ m ∈ Finset.Icc 1 N,
          (if m = 0 then 0 else ∑ k ∈ convIndexSet n (m - 1), ∏ i, f i.castSucc (k i)) *
            f (Fin.last n) (N + 1 - m) =
        ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ convIndexSet n (m - 1),
          (∏ i, f i.castSucc (k i)) * f (Fin.last n) (N + 1 - m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
      rw [ite_eq_right hm1, Finset.sum_mul]
    rw [h1, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun ⟨m, k⟩ _ ↦ ?_
    dsimp [g]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [dirichletConv_comm, dirichletConv_apply]
  refine (Finset.sum_bij (fun k _ ↦
      (⟨∑ i : Fin n, k i.castSucc, fun i ↦ k i.castSucc⟩ : Σ _ : ℕ, Fin n → ℕ))
      ?_ ?_ ?_ ?_).trans hsum.symm
  · intro k hk
    rw [mem_convIndexSet] at hk
    have hk_sum : (∑ i : Fin n, k i.castSucc) + k (Fin.last n) = N + 1 := by
      simpa [Fin.sum_univ_castSucc] using hk.2
    have hge1 : 1 ≤ ∑ i : Fin n, k i.castSucc := by
      let z0 : Fin n := ⟨0, by omega⟩
      have h0 := (hk.1 z0.castSucc).1
      calc 1 ≤ k z0.castSucc := h0
        _ ≤ ∑ i : Fin n, k i.castSucc :=
          Finset.single_le_sum (f := fun i : Fin n ↦ k i.castSucc)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hleN : ∑ i : Fin n, k i.castSucc ≤ N := by
      have hlast := (hk.1 (Fin.last n)).1
      omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hge1, hleN⟩, mem_convIndexSet.mpr ⟨?_, ?_⟩⟩
    · intro i
      refine ⟨(hk.1 i.castSucc).1, ?_⟩
      let z0 : Fin n := ⟨0, by omega⟩
      obtain ⟨j, hjne⟩ : ∃ j : Fin n, j ≠ i := by
        rcases eq_or_ne i z0 with rfl | hi
        · exact ⟨⟨1, by omega⟩, by simp [z0, Fin.ext_iff]⟩
        · exact ⟨z0, hi.symm⟩
      have hj1 : 1 ≤ k j.castSucc := (hk.1 j.castSucc).1
      have hsplit : ∑ l : Fin n, k l.castSucc =
          k i.castSucc + ∑ l ∈ Finset.univ.erase i, k l.castSucc := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hjle : k j.castSucc ≤ ∑ l ∈ Finset.univ.erase i, k l.castSucc :=
        Finset.single_le_sum (f := fun l : Fin n ↦ k l.castSucc)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩)
      dsimp only
      omega
    · dsimp only
      omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [mem_convIndexSet] at hk₁ hk₂
    have h1 : (fun i : Fin n ↦ k₁ i.castSucc) = (fun i : Fin n ↦ k₂ i.castSucc) :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    have hm : ∑ i : Fin n, k₁ i.castSucc = ∑ i : Fin n, k₂ i.castSucc :=
      (Sigma.ext_iff.mp h).1
    have hs₁ : (∑ i : Fin n, k₁ i.castSucc) + k₁ (Fin.last n) = N + 1 := by
      simpa [Fin.sum_univ_castSucc] using hk₁.2
    have hs₂ : (∑ i : Fin n, k₂ i.castSucc) + k₂ (Fin.last n) = N + 1 := by
      simpa [Fin.sum_univ_castSucc] using hk₂.2
    ext i
    refine Fin.lastCases ?_ (fun j ↦ congrFun h1 j) i
    omega
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hm, hk⟩
    rw [Finset.mem_Icc] at hm
    rw [mem_convIndexSet] at hk
    refine ⟨g p, mem_convIndexSet.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [g, Fin.snoc_last]; omega
      · have hj2 := (hk.1 j).2
        simp only [g, Fin.snoc_castSucc]; exact ⟨(hk.1 j).1, by omega⟩
    · dsimp [g]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · refine Sigma.ext ?_ ?_
      · dsimp [g]; simp only [Fin.snoc_castSucc]; omega
      · exact heq_of_eq (by ext j; simp [g])
  · intro k hk
    rw [mem_convIndexSet] at hk
    have hk_sum : (∑ i : Fin n, k i.castSucc) + k (Fin.last n) = N + 1 := by
      simpa [Fin.sum_univ_castSucc] using hk.2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp [g]; rw [Fin.snoc_last]; congr 1; omega
    · simp only [g, Fin.snoc_castSucc]

end FiniteAlgebra

/-! ### Infinite-series Dirichlet series, generating functions, and convolutions -/

/-- Weighted infinite Dirichlet series `∑' n : ι, a n / x n ^ N`. -/
noncomputable def dirichletSeries {ι : Type*} (x a : ι → ℂ) (N : ℕ) : ℂ :=
  ∑' n : ι, a n / x n ^ N

/-- Unfolding lemma for `dirichletSeries`. -/
theorem dirichletSeries_def {ι : Type*} :
    @dirichletSeries ι = fun x a N ↦ ∑' n : ι, a n / x n ^ N := by rfl

/-- Evaluation lemma for `dirichletSeries`. -/
@[simp, grind =]
theorem dirichletSeries_apply {ι : Type*} (x a : ι → ℂ) (N : ℕ) :
    dirichletSeries x a N = ∑' n : ι, a n / x n ^ N := by rfl

/-- Infinite-series zeta generating function `∑' n : ι, a n * (z / (x n - z))`. -/
noncomputable def zetaGenFun {ι : Type*} (x a : ι → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ι, a n * (z / (x n - z))

/-- Unfolding lemma for `zetaGenFun`. -/
theorem zetaGenFun_def {ι : Type*} :
    @zetaGenFun ι = fun x a z ↦ ∑' n : ι, a n * (z / (x n - z)) := by rfl

/-- Evaluation lemma for `zetaGenFun`. -/
@[simp, grind =]
theorem zetaGenFun_apply {ι : Type*} (x a : ι → ℂ) (z : ℂ) :
    zetaGenFun x a z = ∑' n : ι, a n * (z / (x n - z)) := by rfl


end Papers.arxiv_2107_06457
