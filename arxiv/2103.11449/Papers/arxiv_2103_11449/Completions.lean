module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2103_11449.FiniteTernaryGrassmann

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Completions of Ternary Grassmann Algebras

Analytic completion theory for Section 3 (``) of Daniel Alpay,
Paula Cerejeiras, and Uwe Kähler, *Generalized Grassmann algebras and applications to stochastic
processes*, `arXiv:2103.11449`.

## Main declarations

- `Papers.arxiv_2103_11449.TernaryIndex.leFinset`: finite set of ternary multi-indices
  coordinatewise below `γ`.
- `Papers.arxiv_2103_11449.ternaryConv`: finite-sum ternary Grassmann convolution on coefficient
  sequences (`ternaryConv_assoc`, `coeff_mul_eq_ternaryConv`).
- `Papers.arxiv_2103_11449.InfiniteTernaryGrassmann`: the infinite-dimensional ternary Grassmann
  algebra $\mathcal{G}_3 = \mathrm{TernaryGrassmann}\ \mathbb{N}$.
- `Papers.arxiv_2103_11449.pNorm`: the $\ell^p$-norm on ternary Grassmann algebras, together with
  $\ell^1$-submultiplicativity and iterated Cauchy–Schwarz bounds (`pNorm_one_mul_le`,
  `pNorm_pow_mul_le_left`, `pNorm_pow_mul_le_right`).
- `Papers.arxiv_2103_11449.TernaryCompletion`: $\ell^p$-completion
  $\overline{\mathcal{G}}_3^{(p)}$ with canonical dense isometric embedding `embedToCompletion`.
- `Papers.arxiv_2103_11449.TernaryBanachAlgebra`: the $\ell^1$ Banach algebra
  $\overline{\mathcal{G}}_3^{(1)}$ equipped with `NormedRing`, `NormedAlgebra ℂ`, `CompleteSpace`,
  `toLpEquiv`, and dense algebra embedding `embedToBanachAlgebra`.
- `Papers.arxiv_2103_11449.TernaryFockSpace`: the Hilbert space $\overline{\mathcal{G}}_3^{(2)}$
  with explicit inner product formulas (`inner_ternaryCompletionTwo_eq_tsum`,
  `paperInner_eq_inner_swap`).
- `Papers.arxiv_2103_11449.pseudoConjCompletion`: contractive extension of pseudo-conjugation
  to $\overline{\mathcal{G}}_3^{(p)}$.

## Source correspondence

- ``: `pseudoConjSeq`, `pseudoConjCompletion`,
  `pseudoConjCompletion_embedToCompletion`, `norm_pseudoConjCompletion_le`
- ``: `ternaryConv`, `coeff_mul_eq_ternaryConv`
- ``, ``: `pNorm`, `pNorm_pow_eq_sum`, `pNorm_one_eq_sum`
- ``, ``, ``: `pNorm_one_mul_le`,
  `pNorm_pow_mul_le_left`, `pNorm_pow_mul_le_right`, `finite_pNorm_one_mul_le`,
  `finite_pNorm_pow_mul_le_left`, `finite_pNorm_pow_mul_le_right`
- ``: `TernaryFockSpace`, `inner_ternaryCompletionTwo_eq_tsum`,
  `paperInner_eq_inner_swap`

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2103_11449

open scoped ENNReal InnerProductSpace

public section

noncomputable section

/-! ### Coordinatewise sub-indices and even multi-indices -/

namespace TernaryIndex

variable {ι : Type*}

@[simp] theorem le_refl (γ : TernaryIndex ι) : γ.Le γ :=
  (le_iff γ γ).mpr fun _ ↦ Nat.le_refl _
@[simp] theorem zero_le (γ : TernaryIndex ι) : (0 : TernaryIndex ι).Le γ :=
  (le_iff 0 γ).mpr fun _ ↦ Nat.zero_le _
theorem le_trans {ν μ γ : TernaryIndex ι} (h₁ : ν.Le μ) (h₂ : μ.Le γ) : ν.Le γ :=
  (le_iff ν γ).mpr fun i ↦ Nat.le_trans ((le_iff ν μ).mp h₁ i) ((le_iff μ γ).mp h₂ i)
theorem le_antisymm {ν μ : TernaryIndex ι} (h₁ : ν.Le μ) (h₂ : μ.Le ν) : ν = μ :=
  ext_apply fun i ↦ Nat.le_antisymm ((le_iff ν μ).mp h₁ i) ((le_iff μ ν).mp h₂ i)
theorem subOfLe_le {ν γ : TernaryIndex ι} (h : ν.Le γ) : (subOfLe h).Le γ :=
  (le_iff _ _).mpr fun i ↦ by rw [subOfLe_apply]; exact Nat.sub_le _ _
@[simp] theorem subOfLe_zero (γ : TernaryIndex ι) : subOfLe (zero_le γ) = γ := by ext i; simp
@[simp] theorem subOfLe_self (γ : TernaryIndex ι) : subOfLe (le_refl γ) = 0 := by ext i; simp

@[simp] theorem subOfLe_eq_zero_iff {ν γ : TernaryIndex ι} (h : ν.Le γ) :
    subOfLe h = 0 ↔ ν = γ := by
  refine ⟨fun h0 ↦ ext_apply fun i ↦ ?_, fun heq ↦ by subst heq; exact subOfLe_self ν⟩
  have hi := DFunLike.congr_fun h0 i; rw [subOfLe_apply, zero_apply] at hi
  have := (le_iff ν γ).mp h i; omega

@[simp] theorem subOfLe_subOfLe {ν γ : TernaryIndex ι} (h : ν.Le γ) :
    subOfLe (subOfLe_le h) = ν := by
  ext i; rw [toFinsupp_apply, toFinsupp_apply, subOfLe_apply, subOfLe_apply]
  exact Nat.sub_sub_self ((le_iff ν γ).mp h i)

theorem le_addOfCanAdd_left {ν μ : TernaryIndex ι} (h : ν.CanAdd μ) :
    ν.Le (addOfCanAdd h) :=
  (le_iff _ _).mpr fun i ↦ by rw [addOfCanAdd_apply]; exact Nat.le_add_right _ _

theorem le_addOfCanAdd_right {ν μ : TernaryIndex ι} (h : ν.CanAdd μ) :
    μ.Le (addOfCanAdd h) :=
  (le_iff _ _).mpr fun i ↦ by rw [addOfCanAdd_apply]; exact Nat.le_add_left _ _

theorem eq_subOfLe_of_addOfCanAdd_eq {ν μ γ : TernaryIndex ι}
    (hcan : ν.CanAdd μ) (hadd : addOfCanAdd hcan = γ) (hle : ν.Le γ) :
    μ = subOfLe hle := by
  ext i; have hi := DFunLike.congr_fun hadd i; rw [addOfCanAdd_apply] at hi
  rw [toFinsupp_apply, toFinsupp_apply, subOfLe_apply]; omega

/-- The finite set of all ternary multi-indices `ν` satisfying `ν.Le γ`. -/
def leFinset (γ : TernaryIndex ι) : Finset (TernaryIndex ι) := by
  classical
  exact (γ.toFinsupp.support.pi fun i ↦ Finset.Iic (γ i)).image fun f ↦
    ⟨Finsupp.onFinset γ.toFinsupp.support
      (fun i ↦ if hi : i ∈ γ.toFinsupp.support then min (f i hi) 2 else 0)
      (fun i hi ↦ by by_contra hnot; exact hi (by simp [hnot])),
      fun i ↦ by
        simp only [Finsupp.onFinset_apply]; split_ifs
        · exact Nat.min_le_right _ _
        · exact Nat.zero_le 2⟩

/-- Membership in `γ.leFinset` is equivalent to `ν.Le γ`. -/
@[simp] theorem mem_leFinset_iff {ν γ : TernaryIndex ι} : ν ∈ γ.leFinset ↔ ν.Le γ := by
  classical
  simp only [leFinset, Finset.mem_image, Finset.mem_pi, Finset.mem_Iic]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩; rw [le_iff]; intro i
    simp only [coe_mk, Finsupp.onFinset_apply]; split_ifs with hi
    · exact Nat.le_trans (Nat.min_le_left _ _) (hf i hi)
    · exact Nat.zero_le _
  · intro hle; refine ⟨fun i _ ↦ ν i, fun i _ ↦ (le_iff ν γ).mp hle i, ?_⟩
    ext i; simp only [toFinsupp_apply, Finsupp.onFinset_apply]; split_ifs with hi
    · exact Nat.min_eq_left (ν.le_two i)
    · have hγ0 : γ i = 0 := Finsupp.notMem_support_iff.mp hi
      have hν0 := (le_iff ν γ).mp hle i; omega

theorem zero_mem_leFinset (γ : TernaryIndex ι) : (0 : TernaryIndex ι) ∈ γ.leFinset :=
  mem_leFinset_iff.mpr (zero_le γ)
theorem self_mem_leFinset (γ : TernaryIndex ι) : γ ∈ γ.leFinset :=
  mem_leFinset_iff.mpr (le_refl γ)
theorem subOfLe_mem_leFinset {ν γ : TernaryIndex ι} (h : ν.Le γ) : subOfLe h ∈ γ.leFinset :=
  mem_leFinset_iff.mpr (subOfLe_le h)
@[simp] theorem leFinset_zero : (0 : TernaryIndex ι).leFinset = {0} := by
  ext ν; simp only [mem_leFinset_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm h (zero_le ν), fun h ↦ by subst h; exact le_refl 0⟩

/-- Predicate asserting that every entry of `ν` is even (`0` or `2`). -/
def IsEven (ν : TernaryIndex ι) : Prop := ∀ i, ν i = 0 ∨ ν i = 2

theorem isEven_iff (ν : TernaryIndex ι) : ν.IsEven ↔ ∀ i, ν i = 0 ∨ ν i = 2 := by rfl

theorem isEven_iff_mem_support (ν : TernaryIndex ι) :
    ν.IsEven ↔ ∀ i ∈ ν.toFinsupp.support, ν i = 0 ∨ ν i = 2 := by
  rw [isEven_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ ν.toFinsupp.support
  · exact h i hi
  · exact Or.inl (Finsupp.notMem_support_iff.mp hi)

instance instDecidableIsEven (ν : TernaryIndex ι) : Decidable ν.IsEven :=
  decidable_of_iff (∀ i ∈ ν.toFinsupp.support, ν i = 0 ∨ ν i = 2) (isEven_iff_mem_support ν).symm

/-- Halving an even ternary multi-index to a binary multi-index. -/
def halfOfIsEven {ν : TernaryIndex ι} (h : ν.IsEven) : TernaryIndex ι :=
  ⟨Finsupp.onFinset ν.toFinsupp.support (fun i ↦ ν i / 2) fun i hi ↦ by
    rw [Finsupp.mem_support_iff]; intro h0; exact hi (by rw [toFinsupp_apply] at h0; simp [h0]),
    fun i ↦ by simp only [Finsupp.onFinset_apply]; rcases h i with h0 | h2 <;> omega⟩

@[simp] theorem halfOfIsEven_apply {ν : TernaryIndex ι} (h : ν.IsEven) (i : ι) :
    halfOfIsEven h i = ν i / 2 := by
  rw [← toFinsupp_apply, halfOfIsEven, Finsupp.onFinset_apply]

theorem isBinary_halfOfIsEven {ν : TernaryIndex ι} (h : ν.IsEven) : (halfOfIsEven h).IsBinary :=
  (isBinary_iff _).mpr fun i ↦ by
    rw [halfOfIsEven_apply]; rcases (isEven_iff ν).mp h i with h0 | h2 <;> omega

theorem isEven_doubleOfIsBinary {μ : TernaryIndex ι} (h : μ.IsBinary) :
    (doubleOfIsBinary h).IsEven :=
  (isEven_iff _).mpr fun i ↦ by
    rw [doubleOfIsBinary_apply]; have := (isBinary_iff μ).mp h i; omega

@[simp] theorem doubleOfIsBinary_halfOfIsEven {ν : TernaryIndex ι} (h : ν.IsEven) :
    doubleOfIsBinary (isBinary_halfOfIsEven h) = ν := by
  ext i; rw [toFinsupp_apply, toFinsupp_apply, doubleOfIsBinary_apply, halfOfIsEven_apply]
  rcases (isEven_iff ν).mp h i with h0 | h2 <;> omega

@[simp] theorem halfOfIsEven_doubleOfIsBinary {μ : TernaryIndex ι} (h : μ.IsBinary) :
    halfOfIsEven (isEven_doubleOfIsBinary h) = μ := by
  ext i; rw [toFinsupp_apply, toFinsupp_apply, halfOfIsEven_apply, doubleOfIsBinary_apply]; omega

end TernaryIndex

/-! ### Finite-sum ternary Grassmann convolution -/

private theorem coeff_eq_zero_of_notMem_support {ι : Type*} [LinearOrder ι]
    {z : TernaryGrassmann ι} {ν : TernaryIndex ι} (h : ν ∉ z.toFinsupp.support) :
    z.coeff ν = 0 := by rw [TernaryGrassmann.coeff_def]; exact Finsupp.notMem_support_iff.mp h

/-- Unit sequence `δ_0` supported at the zero multi-index. -/
def oneSeq {ι : Type*} (ν : TernaryIndex ι) : ℂ := by
  classical exact if ν = 0 then 1 else 0

theorem oneSeq_apply {ι : Type*} [DecidableEq ι] (ν : TernaryIndex ι) :
    oneSeq ν = if ν = 0 then 1 else 0 := by classical simp [oneSeq]
@[simp] theorem oneSeq_zero {ι : Type*} : oneSeq (0 : TernaryIndex ι) = 1 := by
  classical simp [oneSeq]
@[simp] theorem oneSeq_of_ne_zero {ι : Type*} {ν : TernaryIndex ι} (h : ν ≠ 0) :
    oneSeq ν = 0 := by classical simp [oneSeq, h]

/-- Finite-sum ternary Grassmann convolution `(f * g)_γ = ∑_{ν ≤ γ} σ(ν, γ - ν) f_ν g_{γ - ν}`. -/
def ternaryConv {ι : Type*} [LinearOrder ι] (f g : TernaryIndex ι → ℂ)
    (γ : TernaryIndex ι) : ℂ :=
  ∑ ν ∈ γ.leFinset,
    if h : ν.Le γ then
      TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * f ν * g (TernaryIndex.subOfLe h)
    else 0

theorem ternaryConv_def {ι : Type*} [LinearOrder ι] (f g : TernaryIndex ι → ℂ)
    (γ : TernaryIndex ι) :
    ternaryConv f g γ =
      ∑ ν ∈ γ.leFinset,
        if h : ν.Le γ then
          TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * f ν * g (TernaryIndex.subOfLe h)
        else 0 := by rfl

@[simp] theorem ternaryConv_zero_left {ι : Type*} [LinearOrder ι]
    (g : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) : ternaryConv 0 g γ = 0 := by
  simp [ternaryConv_def]
@[simp] theorem ternaryConv_zero_right {ι : Type*} [LinearOrder ι]
    (f : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) : ternaryConv f 0 γ = 0 := by
  simp [ternaryConv_def]

theorem ternaryConv_add_left {ι : Type*} [LinearOrder ι]
    (f₁ f₂ g : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) :
    ternaryConv (f₁ + f₂) g γ = ternaryConv f₁ g γ + ternaryConv f₂ g γ := by
  simp only [ternaryConv_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

theorem ternaryConv_add_right {ι : Type*} [LinearOrder ι]
    (f g₁ g₂ : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) :
    ternaryConv f (g₁ + g₂) γ = ternaryConv f g₁ γ + ternaryConv f g₂ γ := by
  simp only [ternaryConv_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

theorem ternaryConv_smul_left {ι : Type*} [LinearOrder ι]
    (c : ℂ) (f g : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) :
    ternaryConv (c • f) g γ = c * ternaryConv f g γ := by
  simp only [ternaryConv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

theorem ternaryConv_smul_right {ι : Type*} [LinearOrder ι]
    (c : ℂ) (f g : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) :
    ternaryConv f (c • g) γ = c * ternaryConv f g γ := by
  simp only [ternaryConv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring

@[simp] theorem ternaryConv_one_left {ι : Type*} [LinearOrder ι]
    (g : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) : ternaryConv oneSeq g γ = g γ := by
  rw [ternaryConv_def, Finset.sum_eq_single (0 : TernaryIndex ι)]
  · simp [TernaryIndex.zero_le]
  · intro ν _ hne; split_ifs <;> simp [hne]
  · intro h0; exact (h0 (TernaryIndex.zero_mem_leFinset γ)).elim

@[simp] theorem ternaryConv_one_right {ι : Type*} [LinearOrder ι]
    (f : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) : ternaryConv f oneSeq γ = f γ := by
  rw [ternaryConv_def, Finset.sum_eq_single γ]
  · simp [TernaryIndex.le_refl]
  · intro ν _ hne; split_ifs with h
    · have hsub : TernaryIndex.subOfLe h ≠ 0 := by
        simpa [TernaryIndex.subOfLe_eq_zero_iff] using hne
      simp [hsub]
    · rfl
  · intro hγ; exact (hγ (TernaryIndex.self_mem_leFinset γ)).elim

private theorem ternaryConv_eq_double_sum_of_superset {ι : Type*} [LinearOrder ι]
    (f g : TernaryIndex ι → ℂ) {α : TernaryIndex ι} {S : Finset (TernaryIndex ι)}
    (hS : α.leFinset ⊆ S) :
    ternaryConv f g α =
      ∑ ν ∈ S, ∑ μ ∈ S,
        if h : ν.CanAdd μ then
          if TernaryIndex.addOfCanAdd h = α then TernaryIndex.sigma ν μ * f ν * g μ else 0
        else 0 := by
  rw [ternaryConv_def, ← Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hle : ν.Le α := TernaryIndex.mem_leFinset_iff.mp hν
    simp only [hle, ↓reduceDIte]
    rw [Finset.sum_eq_single (TernaryIndex.subOfLe hle)]
    · simp only [TernaryIndex.canAdd_subOfLe hle, TernaryIndex.addOfCanAdd_subOfLe hle,
        ↓reduceDIte, ↓reduceIte]
    · intro μ _ hne; split_ifs with hcan hadd
      · exact (hne (TernaryIndex.eq_subOfLe_of_addOfCanAdd_eq hcan hadd hle)).elim
      · rfl
      · rfl
    · intro hnot; exact (hnot (hS (TernaryIndex.subOfLe_mem_leFinset hle))).elim
  · intro ν _ hnot
    have hle : ¬ ν.Le α := fun h ↦ hnot (TernaryIndex.mem_leFinset_iff.mpr h)
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    split_ifs with hcan hadd
    · exact (hle (hadd ▸ TernaryIndex.le_addOfCanAdd_left hcan)).elim
    · rfl
    · rfl

/-- Product coefficients in `TernaryGrassmann ι` are given by `ternaryConv`. -/
theorem coeff_mul_eq_ternaryConv {ι : Type*} [LinearOrder ι]
    (z w : TernaryGrassmann ι) (γ : TernaryIndex ι) :
    (z * w).coeff γ = ternaryConv z.coeff w.coeff γ := by
  classical
  let S := z.toFinsupp.support ∪ w.toFinsupp.support ∪ γ.leFinset
  rw [TernaryGrassmann.coeff_mul,
    ternaryConv_eq_double_sum_of_superset z.coeff w.coeff (S := S) Finset.subset_union_right]
  simp only [Finsupp.sum]
  rw [← Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)]
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)]
    · refine Finset.sum_congr rfl fun μ _ ↦ ?_; simp [TernaryGrassmann.coeff_def]
    · intro μ _ hnot; have hw0 := coeff_eq_zero_of_notMem_support hnot; split_ifs <;> simp [hw0]
  · intro ν _ hnot; have hz0 := coeff_eq_zero_of_notMem_support hnot
    refine Finset.sum_eq_zero fun _ _ ↦ ?_; split_ifs <;> simp [hz0]

/-- Restrict a coefficient sequence to `γ.leFinset` as an element of `TernaryGrassmann ι`. -/
private def restrictToLe {ι : Type*} [LinearOrder ι] (γ : TernaryIndex ι)
    (f : TernaryIndex ι → ℂ) : TernaryGrassmann ι :=
  TernaryGrassmann.ofFinsupp <| by
    classical
    exact Finsupp.onFinset γ.leFinset (fun ν ↦ if ν ∈ γ.leFinset then f ν else 0)
      fun ν hν ↦ by by_contra hnot; exact hν (by simp [hnot])

private theorem coeff_restrictToLe {ι : Type*} [LinearOrder ι] (γ : TernaryIndex ι)
    (f : TernaryIndex ι → ℂ) {α : TernaryIndex ι} (hα : α.Le γ) :
    (restrictToLe γ f).coeff α = f α := by
  classical
  simp [restrictToLe, hα]

private theorem ternaryConv_eq_of_eq_on_le {ι : Type*} [LinearOrder ι]
    {f₁ f₂ g₁ g₂ : TernaryIndex ι → ℂ} {α : TernaryIndex ι}
    (hf : ∀ ν, ν.Le α → f₁ ν = f₂ ν) (hg : ∀ μ, μ.Le α → g₁ μ = g₂ μ) :
    ternaryConv f₁ g₁ α = ternaryConv f₂ g₂ α := by
  rw [ternaryConv_def, ternaryConv_def]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hle : ν.Le α := TernaryIndex.mem_leFinset_iff.mp hν
  simp only [hle, ↓reduceDIte, hf ν hle, hg _ (TernaryIndex.subOfLe_le hle)]

/-- Associativity of the finite-sum ternary Grassmann convolution. -/
theorem ternaryConv_assoc {ι : Type*} [LinearOrder ι]
    (f g h : TernaryIndex ι → ℂ) (γ : TernaryIndex ι) :
    ternaryConv (ternaryConv f g) h γ = ternaryConv f (ternaryConv g h) γ := by
  let zf := restrictToLe γ f
  let zg := restrictToLe γ g
  let zh := restrictToLe γ h
  have hfg : ∀ α, α.Le γ → ternaryConv f g α = (zf * zg).coeff α := fun α hα ↦ by
    rw [coeff_mul_eq_ternaryConv]
    exact ternaryConv_eq_of_eq_on_le
      (fun ν hν ↦ (coeff_restrictToLe γ f (TernaryIndex.le_trans hν hα)).symm)
      (fun μ hμ ↦ (coeff_restrictToLe γ g (TernaryIndex.le_trans hμ hα)).symm)
  have hgh : ∀ α, α.Le γ → ternaryConv g h α = (zg * zh).coeff α := fun α hα ↦ by
    rw [coeff_mul_eq_ternaryConv]
    exact ternaryConv_eq_of_eq_on_le
      (fun ν hν ↦ (coeff_restrictToLe γ g (TernaryIndex.le_trans hν hα)).symm)
      (fun μ hμ ↦ (coeff_restrictToLe γ h (TernaryIndex.le_trans hμ hα)).symm)
  calc
    ternaryConv (ternaryConv f g) h γ
      = ternaryConv (zf * zg).coeff zh.coeff γ :=
        ternaryConv_eq_of_eq_on_le hfg (fun μ hμ ↦ (coeff_restrictToLe γ h hμ).symm)
    _ = ((zf * zg) * zh).coeff γ := (coeff_mul_eq_ternaryConv _ _ γ).symm
    _ = (zf * (zg * zh)).coeff γ := by rw [mul_assoc]
    _ = ternaryConv zf.coeff (zg * zh).coeff γ := coeff_mul_eq_ternaryConv _ _ γ
    _ = ternaryConv f (ternaryConv g h) γ :=
        ternaryConv_eq_of_eq_on_le (fun ν hν ↦ coeff_restrictToLe γ f hν)
          (fun μ hμ ↦ (hgh μ hμ).symm)

/-! ### Infinite ternary Grassmann algebra and $p$-norm -/

/-- The infinite-dimensional ternary Grassmann algebra $\mathcal{G}_3$. -/
abbrev InfiniteTernaryGrassmann : Type := TernaryGrassmann ℕ

/-- The $\ell^p$-norm $\|z\|_p = (\sum_{\nu} |z_\nu|^p)^{1/p}$ on `TernaryGrassmann ι`. -/
def pNorm {ι : Type*} [LinearOrder ι] (p : ℝ) (z : TernaryGrassmann ι) : ℝ :=
  (∑ ν ∈ z.toFinsupp.support, ‖z.coeff ν‖ ^ p) ^ p⁻¹

theorem pNorm_def {ι : Type*} [LinearOrder ι] (p : ℝ) (z : TernaryGrassmann ι) :
    pNorm p z = (∑ ν ∈ z.toFinsupp.support, ‖z.coeff ν‖ ^ p) ^ p⁻¹ := by rfl
theorem pNorm_nonneg {ι : Type*} [LinearOrder ι] (p : ℝ) (z : TernaryGrassmann ι) :
    0 ≤ pNorm p z :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
@[simp] theorem pNorm_zero {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : p ≠ 0) :
    pNorm p (0 : TernaryGrassmann ι) = 0 := by simp [pNorm_def, Real.zero_rpow (inv_ne_zero hp)]
@[simp] theorem pNorm_basis {ι : Type*} [LinearOrder ι] (p : ℝ) (ν : TernaryIndex ι) :
    pNorm p (TernaryGrassmann.basis ν) = 1 := by simp [pNorm_def]
@[simp] theorem pNorm_one {ι : Type*} [LinearOrder ι] (p : ℝ) :
    pNorm p (1 : TernaryGrassmann ι) = 1 := by rw [← TernaryGrassmann.basis_zero, pNorm_basis]

theorem pNorm_eq_sum_of_subset {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 0 < p)
    {z : TernaryGrassmann ι} {s : Finset (TernaryIndex ι)} (hs : z.toFinsupp.support ⊆ s) :
    pNorm p z = (∑ ν ∈ s, ‖z.coeff ν‖ ^ p) ^ p⁻¹ := by
  rw [pNorm_def]; congr 1
  refine Finset.sum_subset hs fun ν _ hnot ↦ ?_
  rw [coeff_eq_zero_of_notMem_support hnot, norm_zero, Real.zero_rpow hp.ne']

theorem pNorm_rpow_eq_sum {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 0 < p)
    (z : TernaryGrassmann ι) :
    pNorm p z ^ p = ∑ ν ∈ z.toFinsupp.support, ‖z.coeff ν‖ ^ p := by
  rw [pNorm_def, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem pNorm_pow_eq_sum {ι : Type*} [LinearOrder ι] {p : ℕ} (hp : 0 < p)
    (z : TernaryGrassmann ι) :
    pNorm (p : ℝ) z ^ p = ∑ ν ∈ z.toFinsupp.support, ‖z.coeff ν‖ ^ p := by
  rw [← Real.rpow_natCast, pNorm_rpow_eq_sum (Nat.cast_pos.mpr hp)]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_natCast _ _

theorem pNorm_one_eq_sum {ι : Type*} [LinearOrder ι] (z : TernaryGrassmann ι) :
    pNorm 1 z = ∑ ν ∈ z.toFinsupp.support, ‖z.coeff ν‖ := by simp [pNorm_def]

theorem pNorm_eq_zero_iff {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 0 < p)
    {z : TernaryGrassmann ι} : pNorm p z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact pNorm_zero hp.ne'⟩
  have hsum : ∑ ν ∈ z.toFinsupp.support, ‖z.coeff ν‖ ^ p = 0 := by
    rw [← pNorm_rpow_eq_sum hp, h, Real.zero_rpow hp.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _] at hsum
  ext ν; rw [TernaryGrassmann.coeff_zero]
  by_cases hν : ν ∈ z.toFinsupp.support
  · exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp (hsum ν hν))
  · exact coeff_eq_zero_of_notMem_support hν

theorem pNorm_smul {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 0 < p)
    (c : ℂ) (z : TernaryGrassmann ι) : pNorm p (c • z) = ‖c‖ * pNorm p z := by
  have hsub : (c • z).toFinsupp.support ⊆ z.toFinsupp.support := fun ν hν ↦ by
    rw [Finsupp.mem_support_iff] at hν ⊢; intro h0; exact hν (by simp [h0])
  rw [pNorm_eq_sum_of_subset hp hsub, pNorm_def]
  simp only [TernaryGrassmann.coeff_smul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [← Finset.mul_sum,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg c), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-! ### Product norm inequalities (Theorem 3.1) -/

private theorem norm_sum_le_support {ι : Type*} [LinearOrder ι]
    (a b : TernaryGrassmann ι) (γ : TernaryIndex ι)
    (c : (ν : TernaryIndex ι) → ν.Le γ → ℂ) (hc : ∀ ν h, ‖c ν h‖ ≤ 1) :
    ‖∑ ν ∈ γ.leFinset, if h : ν.Le γ then
        c ν h * a.coeff ν * b.coeff (TernaryIndex.subOfLe h) else 0‖ ≤
      ∑ ν ∈ a.toFinsupp.support,
        ‖a.coeff ν‖ * if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0 := by
  classical
  calc
    ‖∑ ν ∈ γ.leFinset, if h : ν.Le γ then
        c ν h * a.coeff ν * b.coeff (TernaryIndex.subOfLe h) else 0‖
      ≤ ∑ ν ∈ γ.leFinset, ‖if h : ν.Le γ then
          c ν h * a.coeff ν * b.coeff (TernaryIndex.subOfLe h) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ ν ∈ γ.leFinset,
          ‖a.coeff ν‖ * if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0 := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_; split_ifs with h
        · rw [norm_mul, norm_mul]
          calc
            ‖c ν h‖ * ‖a.coeff ν‖ * ‖b.coeff (TernaryIndex.subOfLe h)‖
              ≤ 1 * ‖a.coeff ν‖ * ‖b.coeff (TernaryIndex.subOfLe h)‖ := by gcongr; exact hc ν h
            _ = ‖a.coeff ν‖ * ‖b.coeff (TernaryIndex.subOfLe h)‖ := by ring
        · simp
    _ = ∑ ν ∈ a.toFinsupp.support,
          ‖a.coeff ν‖ * if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0 := by
        rw [Finset.sum_subset (Finset.subset_union_left (s₂ := a.toFinsupp.support)),
          ← Finset.sum_subset (Finset.subset_union_right (s₁ := γ.leFinset))]
        · intro ν _ hnot; simp [coeff_eq_zero_of_notMem_support hnot]
        · intro ν _ hnot
          have hle : ¬ ν.Le γ := fun h ↦ hnot (TernaryIndex.mem_leFinset_iff.mpr h)
          simp [hle]

private theorem norm_coeff_mul_le_left {ι : Type*} [LinearOrder ι]
    (z w : TernaryGrassmann ι) (γ : TernaryIndex ι) :
    ‖(z * w).coeff γ‖ ≤
      ∑ ν ∈ z.toFinsupp.support,
        ‖z.coeff ν‖ * if h : ν.Le γ then ‖w.coeff (TernaryIndex.subOfLe h)‖ else 0 := by
  rw [coeff_mul_eq_ternaryConv, ternaryConv_def]
  exact norm_sum_le_support z w γ (fun ν h ↦ TernaryIndex.sigma ν (TernaryIndex.subOfLe h))
    (fun ν h ↦ TernaryIndex.norm_sigma_le_one _ _)

private theorem norm_coeff_mul_le_right {ι : Type*} [LinearOrder ι]
    (z w : TernaryGrassmann ι) (γ : TernaryIndex ι) :
    ‖(z * w).coeff γ‖ ≤
      ∑ μ ∈ w.toFinsupp.support,
        ‖w.coeff μ‖ * if h : μ.Le γ then ‖z.coeff (TernaryIndex.subOfLe h)‖ else 0 := by
  rw [coeff_mul_eq_ternaryConv, ternaryConv_def]
  have hbij :
      (∑ ν ∈ γ.leFinset, if h : ν.Le γ then
          TernaryIndex.sigma ν (TernaryIndex.subOfLe h) * z.coeff ν *
            w.coeff (TernaryIndex.subOfLe h) else 0) =
      ∑ μ ∈ γ.leFinset, if h : μ.Le γ then
          TernaryIndex.sigma (TernaryIndex.subOfLe h) μ * w.coeff μ *
            z.coeff (TernaryIndex.subOfLe h) else 0 :=
    Finset.sum_nbij'
      (fun ν ↦ if h : ν.Le γ then TernaryIndex.subOfLe h else 0)
      (fun μ ↦ if h : μ.Le γ then TernaryIndex.subOfLe h else 0)
      (fun ν hν ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hν
        simp only [hle, ↓reduceDIte]; exact TernaryIndex.subOfLe_mem_leFinset hle)
      (fun μ hμ ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hμ
        simp only [hle, ↓reduceDIte]; exact TernaryIndex.subOfLe_mem_leFinset hle)
      (fun ν hν ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hν
        simp only [hle, TernaryIndex.subOfLe_le hle, ↓reduceDIte, TernaryIndex.subOfLe_subOfLe])
      (fun μ hμ ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hμ
        simp only [hle, TernaryIndex.subOfLe_le hle, ↓reduceDIte, TernaryIndex.subOfLe_subOfLe])
      (fun ν hν ↦ by
        have hle := TernaryIndex.mem_leFinset_iff.mp hν
        simp only [hle, TernaryIndex.subOfLe_le hle, ↓reduceDIte, TernaryIndex.subOfLe_subOfLe]
        ring)
  rw [hbij]
  exact norm_sum_le_support w z γ (fun μ h ↦ TernaryIndex.sigma (TernaryIndex.subOfLe h) μ)
    (fun μ h ↦ TernaryIndex.norm_sigma_le_one _ _)

private theorem sum_subOfLe_rpow_le {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 0 < p)
    (b : TernaryGrassmann ι) (ν : TernaryIndex ι) (S : Finset (TernaryIndex ι)) :
    (∑ γ ∈ S, (if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0) ^ p) ≤
      pNorm p b ^ p := by
  classical
  let f : TernaryIndex ι → TernaryIndex ι := fun γ ↦
    if h : ν.Le γ then TernaryIndex.subOfLe h else 0
  have hinj : Set.InjOn f (S.filter (fun γ ↦ ν.Le γ) : Set (TernaryIndex ι)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hfeq
    have h1 := (Finset.mem_filter.mp hγ₁).2; have h2 := (Finset.mem_filter.mp hγ₂).2
    simp only [f, h1, h2, ↓reduceDIte] at hfeq
    calc
      γ₁ = TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_subOfLe h1) :=
        (TernaryIndex.addOfCanAdd_subOfLe h1).symm
      _ = TernaryIndex.addOfCanAdd (TernaryIndex.canAdd_subOfLe h2) := by ext i; simp [hfeq]
      _ = γ₂ := TernaryIndex.addOfCanAdd_subOfLe h2
  have h1 :
      (∑ γ ∈ S, (if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0) ^ p) =
        ∑ γ ∈ S.filter (fun γ ↦ ν.Le γ), ‖b.coeff (f γ)‖ ^ p := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    split_ifs with h
    · simp [f, h]
    · exact Real.zero_rpow hp.ne'
  rw [h1, ← Finset.sum_image (f := fun μ ↦ ‖b.coeff μ‖ ^ p) hinj, pNorm_rpow_eq_sum hp]
  calc
    ∑ μ ∈ (S.filter (fun γ ↦ ν.Le γ)).image f, ‖b.coeff μ‖ ^ p
      ≤ ∑ μ ∈ b.toFinsupp.support ∪ (S.filter (fun γ ↦ ν.Le γ)).image f, ‖b.coeff μ‖ ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    _ = ∑ μ ∈ b.toFinsupp.support, ‖b.coeff μ‖ ^ p := by
        symm; refine Finset.sum_subset Finset.subset_union_left fun μ _ hnot ↦ ?_
        rw [coeff_eq_zero_of_notMem_support hnot, norm_zero, Real.zero_rpow hp.ne']

private theorem pNorm_rpow_le_of_pointwise {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 1 ≤ p)
    {c a b : TernaryGrassmann ι}
    (hpt : ∀ γ, ‖c.coeff γ‖ ≤
      ∑ ν ∈ a.toFinsupp.support,
        ‖a.coeff ν‖ * if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0) :
    pNorm p c ^ p ≤ pNorm 1 a ^ p * pNorm p b ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases ha : a = 0
  · subst ha
    have hc : c = 0 := by
      ext γ; rw [TernaryGrassmann.coeff_zero]
      exact norm_eq_zero.mp (le_antisymm (by simpa using hpt γ) (norm_nonneg _))
    subst hc; simp [pNorm_zero hp0.ne', pNorm_zero one_ne_zero, Real.zero_rpow hp0.ne']
  have hApos : 0 < pNorm 1 a := lt_of_le_of_ne (pNorm_nonneg 1 a)
    (Ne.symm fun h0 ↦ ha ((pNorm_eq_zero_iff zero_lt_one).mp h0))
  set A := pNorm 1 a
  have hAsum : ∑ ν ∈ a.toFinsupp.support, ‖a.coeff ν‖ / A = 1 := by
    rw [← Finset.sum_div, ← pNorm_one_eq_sum, div_self hApos.ne']
  have hptp : ∀ γ, ‖c.coeff γ‖ ^ p ≤
      A ^ (p - 1) * ∑ ν ∈ a.toFinsupp.support,
        ‖a.coeff ν‖ * (if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0) ^ p := by
    intro γ
    let g : TernaryIndex ι → ℝ := fun ν ↦
      if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0
    have hg_nn : ∀ ν, 0 ≤ g ν := fun ν ↦ by
      dsimp only [g]; split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hdiv : ‖c.coeff γ‖ / A ≤ ∑ ν ∈ a.toFinsupp.support, (‖a.coeff ν‖ / A) * g ν := by
      rw [div_le_iff₀ hApos, Finset.sum_mul]
      calc
        ‖c.coeff γ‖ ≤ ∑ ν ∈ a.toFinsupp.support, ‖a.coeff ν‖ * g ν := hpt γ
        _ = ∑ ν ∈ a.toFinsupp.support, ‖a.coeff ν‖ / A * g ν * A :=
            Finset.sum_congr rfl fun ν _ ↦ by field_simp [hApos.ne']
    have hconv : (∑ ν ∈ a.toFinsupp.support, (‖a.coeff ν‖ / A) * g ν) ^ p ≤
          ∑ ν ∈ a.toFinsupp.support, (‖a.coeff ν‖ / A) * g ν ^ p := by
      simpa [smul_eq_mul] using (convexOn_rpow hp).map_sum_le
        (fun _ _ ↦ div_nonneg (norm_nonneg _) hApos.le) hAsum (fun ν _ ↦ hg_nn ν)
    have hrpow := le_trans
      (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hApos.le) hdiv hp0.le) hconv
    rw [Real.div_rpow (norm_nonneg _) hApos.le, div_le_iff₀ (Real.rpow_pos_of_pos hApos p)] at hrpow
    calc
      ‖c.coeff γ‖ ^ p ≤ (∑ ν ∈ a.toFinsupp.support, (‖a.coeff ν‖ / A) * g ν ^ p) * A ^ p := hrpow
      _ = A ^ (p - 1) * ∑ ν ∈ a.toFinsupp.support, ‖a.coeff ν‖ * g ν ^ p := by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hAp : A ^ p = A * A ^ (p - 1) := by
          rw [← Real.rpow_one_add' hApos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]; ring_nf
        rw [hAp]; field_simp [hApos.ne']
  rw [pNorm_rpow_eq_sum hp0]
  calc
    ∑ γ ∈ c.toFinsupp.support, ‖c.coeff γ‖ ^ p
      ≤ ∑ γ ∈ c.toFinsupp.support, A ^ (p - 1) * ∑ ν ∈ a.toFinsupp.support,
          ‖a.coeff ν‖ * (if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0) ^ p :=
        Finset.sum_le_sum fun γ _ ↦ hptp γ
    _ = A ^ (p - 1) * ∑ ν ∈ a.toFinsupp.support, ‖a.coeff ν‖ *
          ∑ γ ∈ c.toFinsupp.support,
            (if h : ν.Le γ then ‖b.coeff (TernaryIndex.subOfLe h)‖ else 0) ^ p := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ A ^ (p - 1) * ∑ ν ∈ a.toFinsupp.support, ‖a.coeff ν‖ * pNorm p b ^ p := by
        gcongr with ν _; exact sum_subOfLe_rpow_le hp0 b ν c.toFinsupp.support
    _ = A ^ p * pNorm p b ^ p := by
        rw [← Finset.sum_mul, ← pNorm_one_eq_sum]
        have hAp : A ^ (p - 1) * A = A ^ p := by
          conv_lhs => rhs; rw [← Real.rpow_one A]
          rw [← Real.rpow_add hApos]; ring_nf
        rw [← mul_assoc, hAp]

/-- Young's convolution inequality for real `p ≥ 1`:
`‖z * w‖_p ^ p ≤ ‖z‖_1 ^ p * ‖w‖_p ^ p`. -/
theorem pNorm_rpow_mul_le_pNorm_one_mul {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 1 ≤ p)
    (z w : TernaryGrassmann ι) :
    pNorm p (z * w) ^ p ≤ pNorm 1 z ^ p * pNorm p w ^ p :=
  pNorm_rpow_le_of_pointwise hp (norm_coeff_mul_le_left z w)

/-- Symmetric Young's convolution inequality for real `p ≥ 1`:
`‖z * w‖_p ^ p ≤ ‖w‖_1 ^ p * ‖z‖_p ^ p`. -/
theorem pNorm_rpow_mul_le_mul_pNorm_one {ι : Type*} [LinearOrder ι] {p : ℝ} (hp : 1 ≤ p)
    (z w : TernaryGrassmann ι) :
    pNorm p (z * w) ^ p ≤ pNorm 1 w ^ p * pNorm p z ^ p :=
  pNorm_rpow_le_of_pointwise hp (norm_coeff_mul_le_right z w)

/-- Submultiplicativity of the $\ell^1$-norm on ternary Grassmann algebras. -/
theorem pNorm_one_mul_le {ι : Type*} [LinearOrder ι] (z w : TernaryGrassmann ι) :
    pNorm 1 (z * w) ≤ pNorm 1 z * pNorm 1 w := by
  simpa using pNorm_rpow_mul_le_pNorm_one_mul (le_refl (1 : ℝ)) z w

/-- Natural-number form of Young's inequality: `‖z * w‖_p ^ p ≤ ‖z‖_1 ^ p * ‖w‖_p ^ p`. -/
theorem pNorm_pow_mul_le_pNorm_one_mul {ι : Type*} [LinearOrder ι] {p : ℕ} (hp : 1 ≤ p)
    (z w : TernaryGrassmann ι) :
    pNorm (p : ℝ) (z * w) ^ p ≤ pNorm 1 z ^ p * pNorm (p : ℝ) w ^ p := by
  simpa only [Real.rpow_natCast] using pNorm_rpow_mul_le_pNorm_one_mul (Nat.one_le_cast.mpr hp) z w

/-- Symmetric natural-number form of Young's inequality:
`‖z * w‖_p ^ p ≤ ‖w‖_1 ^ p * ‖z‖_p ^ p`. -/
theorem pNorm_pow_mul_le_mul_pNorm_one {ι : Type*} [LinearOrder ι] {p : ℕ} (hp : 1 ≤ p)
    (z w : TernaryGrassmann ι) :
    pNorm (p : ℝ) (z * w) ^ p ≤ pNorm 1 w ^ p * pNorm (p : ℝ) z ^ p := by
  simpa only [Real.rpow_natCast] using pNorm_rpow_mul_le_mul_pNorm_one (Nat.one_le_cast.mpr hp) z w

private theorem prod_rpow_eq_rpow_prod {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem sum_pow_le_rpow_prod_pow_two {α : Type*} (s : Finset α) :
    ∀ {p : ℕ}, 2 ≤ p → ∀ (a : α → ℝ), (∀ i ∈ s, 0 ≤ a i) →
      ∑ i ∈ s, a i ^ p ≤
        (∑ i ∈ s, a i ^ (2 ^ (p - 1))) ^ ((2 ^ (p - 1) : ℕ) : ℝ)⁻¹ *
          ∏ k ∈ Finset.Icc 1 (p - 1),
            (∑ i ∈ s, a i ^ (2 ^ k)) ^ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
    intro a ha
    have hnn : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i hi ↦ pow_nonneg (ha i hi) 2
    simp only [Nat.reduceSub, pow_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_ofNat]
    rw [← Real.rpow_add' hnn (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ ≠ 0)]; norm_num
  | succ p hp ih =>
    intro a ha
    have hS1 : 0 ≤ ∑ i ∈ s, a i ^ (p + 1) := Finset.sum_nonneg fun i hi ↦ pow_nonneg (ha i hi) _
    have hS2 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i hi ↦ pow_nonneg (ha i hi) _
    have hS3 : 0 ≤ ∑ i ∈ s, (a i ^ 2) ^ p :=
      Finset.sum_nonneg fun i hi ↦ pow_nonneg (pow_nonneg (ha i hi) 2) _
    have hcs_sq : (∑ i ∈ s, a i ^ (p + 1)) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, (a i ^ 2) ^ p := by
      rw [Finset.sum_congr rfl fun i _ ↦ pow_succ' (a i) p]
      calc
        (∑ i ∈ s, a i * a i ^ p) ^ 2
          ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, (a i ^ p) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq s a (fun i ↦ a i ^ p)
        _ = (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, (a i ^ 2) ^ p := by
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
    have hcs : ∑ i ∈ s, a i ^ (p + 1) ≤
        (∑ i ∈ s, a i ^ 2) ^ (2 : ℝ)⁻¹ * (∑ i ∈ s, (a i ^ 2) ^ p) ^ (2 : ℝ)⁻¹ := by
      have hpow := Real.rpow_le_rpow (sq_nonneg _) hcs_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      rw [← Real.rpow_natCast (∑ i ∈ s, a i ^ (p + 1)) 2, ← Real.rpow_mul hS1, Nat.cast_ofNat,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Real.mul_rpow hS2 hS3] at hpow
      exact hpow
    have hpow_half : ∀ k : ℕ,
        ((∑ i ∈ s, (a i ^ 2) ^ (2 ^ k)) ^ ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 : ℝ)⁻¹ =
          (∑ i ∈ s, a i ^ (2 ^ (k + 1))) ^ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := fun k ↦ by
      have heq : ∑ i ∈ s, (a i ^ 2) ^ (2 ^ k) = ∑ i ∈ s, a i ^ (2 ^ (k + 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, pow_succ']
      rw [heq, ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ pow_nonneg (ha i hi) _)]
      congr 1; push_cast; rw [pow_succ, mul_inv]
    have hih := ih (fun i ↦ a i ^ 2) (fun i hi ↦ pow_nonneg (ha i hi) 2)
    have hih_half : (∑ i ∈ s, (a i ^ 2) ^ p) ^ (2 : ℝ)⁻¹ ≤
        (∑ i ∈ s, a i ^ (2 ^ p)) ^ ((2 ^ p : ℕ) : ℝ)⁻¹ *
          ∏ k ∈ Finset.Icc 1 (p - 1),
            (∑ i ∈ s, a i ^ (2 ^ (k + 1))) ^ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
      have h1 := Real.rpow_le_rpow hS3 hih (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      have hnn : ∀ m : ℕ, 0 ≤ (∑ i ∈ s, (a i ^ 2) ^ m) ^ (m : ℝ)⁻¹ := fun m ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ pow_nonneg (pow_nonneg (ha i hi) 2) _) _
      rw [Real.mul_rpow (hnn _) (Finset.prod_nonneg fun k _ ↦ hnn _),
        prod_rpow_eq_rpow_prod _ _ _ (fun k _ ↦ hnn _)] at h1
      have hpm1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
      calc
        (∑ i ∈ s, (a i ^ 2) ^ p) ^ (2 : ℝ)⁻¹
          ≤ ((∑ i ∈ s, (a i ^ 2) ^ (2 ^ (p - 1))) ^ ((2 ^ (p - 1) : ℕ) : ℝ)⁻¹) ^ (2 : ℝ)⁻¹ *
              ∏ k ∈ Finset.Icc 1 (p - 1),
                ((∑ i ∈ s, (a i ^ 2) ^ (2 ^ k)) ^ ((2 ^ k : ℕ) : ℝ)⁻¹) ^ (2 : ℝ)⁻¹ := h1
        _ = (∑ i ∈ s, a i ^ (2 ^ p)) ^ ((2 ^ p : ℕ) : ℝ)⁻¹ *
              ∏ k ∈ Finset.Icc 1 (p - 1),
                (∑ i ∈ s, a i ^ (2 ^ (k + 1))) ^ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
            rw [hpow_half (p - 1), hpm1]; congr 1
            exact Finset.prod_congr rfl fun k _ ↦ hpow_half k
    have hprod_shift :
        (∑ i ∈ s, a i ^ 2) ^ (2 : ℝ)⁻¹ *
          ∏ k ∈ Finset.Icc 1 (p - 1),
            (∑ i ∈ s, a i ^ (2 ^ (k + 1))) ^ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ =
        ∏ k ∈ Finset.Icc 1 p, (∑ i ∈ s, a i ^ (2 ^ k)) ^ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
      have hIcc : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hfst : (∑ i ∈ s, a i ^ 2) ^ (2 : ℝ)⁻¹ =
          (∑ i ∈ s, a i ^ (2 ^ 1)) ^ ((2 ^ 1 : ℕ) : ℝ)⁻¹ := by simp
      rw [hfst]; congr 1
      refine Finset.prod_nbij (fun k ↦ k + 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ _ k₂ _ h ↦ by dsimp only at h; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, ?_⟩
          dsimp only; omega)
        (fun _ _ ↦ rfl)
    simp only [Nat.add_sub_cancel]
    calc
      ∑ i ∈ s, a i ^ (p + 1)
        ≤ (∑ i ∈ s, a i ^ 2) ^ (2 : ℝ)⁻¹ * (∑ i ∈ s, (a i ^ 2) ^ p) ^ (2 : ℝ)⁻¹ := hcs
      _ ≤ (∑ i ∈ s, a i ^ 2) ^ (2 : ℝ)⁻¹ *
            ((∑ i ∈ s, a i ^ (2 ^ p)) ^ ((2 ^ p : ℕ) : ℝ)⁻¹ *
              ∏ k ∈ Finset.Icc 1 (p - 1),
                (∑ i ∈ s, a i ^ (2 ^ (k + 1))) ^ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) := by gcongr
      _ = (∑ i ∈ s, a i ^ (2 ^ p)) ^ ((2 ^ p : ℕ) : ℝ)⁻¹ *
            ((∑ i ∈ s, a i ^ 2) ^ (2 : ℝ)⁻¹ *
              ∏ k ∈ Finset.Icc 1 (p - 1),
                (∑ i ∈ s, a i ^ (2 ^ (k + 1))) ^ ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) := by ring
      _ = (∑ i ∈ s, a i ^ (2 ^ p)) ^ ((2 ^ p : ℕ) : ℝ)⁻¹ *
            ∏ k ∈ Finset.Icc 1 p, (∑ i ∈ s, a i ^ (2 ^ k)) ^ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
          rw [hprod_shift]

/-- Iterated Cauchy–Schwarz inequality for `pNorm`:
for `2 ≤ p`, `‖w‖_p ^ p ≤ ‖w‖_{2^{p-1}} * ∏_{k=1}^{p-1} ‖w‖_{2^k}`. -/
theorem pNorm_pow_le_prod_pow_two {ι : Type*} [LinearOrder ι] {p : ℕ} (hp : 2 ≤ p)
    (w : TernaryGrassmann ι) :
    pNorm (p : ℝ) w ^ p ≤
      pNorm ((2 ^ (p - 1) : ℕ) : ℝ) w *
        ∏ k ∈ Finset.Icc 1 (p - 1), pNorm ((2 ^ k : ℕ) : ℝ) w := by
  rw [pNorm_pow_eq_sum (lt_of_lt_of_le (by decide : 0 < 2) hp)]
  have h := sum_pow_le_rpow_prod_pow_two w.toFinsupp.support hp (fun ν ↦ ‖w.coeff ν‖)
    (fun _ _ ↦ norm_nonneg _)
  have hconv : ∀ m : ℕ,
      (∑ ν ∈ w.toFinsupp.support, ‖w.coeff ν‖ ^ m) ^ (m : ℝ)⁻¹ = pNorm (m : ℝ) w := fun m ↦ by
    rw [pNorm_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Real.rpow_natCast _ _).symm
  simpa only [hconv] using h

/-- Left product $p$-norm bound for `p ≥ 2`:
`‖z * w‖_p ^ p ≤ ‖z‖_1 ^ p * ‖w‖_{2^{p-1}} * ∏_{k=1}^{p-1} ‖w‖_{2^k}`. -/
theorem pNorm_pow_mul_le_left {ι : Type*} [LinearOrder ι] {p : ℕ} (hp : 2 ≤ p)
    (z w : TernaryGrassmann ι) :
    pNorm (p : ℝ) (z * w) ^ p ≤
      pNorm 1 z ^ p * pNorm ((2 ^ (p - 1) : ℕ) : ℝ) w *
        ∏ k ∈ Finset.Icc 1 (p - 1), pNorm ((2 ^ k : ℕ) : ℝ) w := by
  rw [mul_assoc]
  exact le_trans (pNorm_pow_mul_le_pNorm_one_mul (le_trans (by decide : 1 ≤ 2) hp) z w)
    (mul_le_mul_of_nonneg_left (pNorm_pow_le_prod_pow_two hp w) (pow_nonneg (pNorm_nonneg 1 z) p))

/-- Right product $p$-norm bound for `p ≥ 2`:
`‖z * w‖_p ^ p ≤ ‖w‖_1 ^ p * ‖z‖_{2^{p-1}} * ∏_{k=1}^{p-1} ‖z‖_{2^k}`. -/
theorem pNorm_pow_mul_le_right {ι : Type*} [LinearOrder ι] {p : ℕ} (hp : 2 ≤ p)
    (z w : TernaryGrassmann ι) :
    pNorm (p : ℝ) (z * w) ^ p ≤
      pNorm 1 w ^ p * pNorm ((2 ^ (p - 1) : ℕ) : ℝ) z *
        ∏ k ∈ Finset.Icc 1 (p - 1), pNorm ((2 ^ k : ℕ) : ℝ) z := by
  rw [mul_assoc]
  exact le_trans (pNorm_pow_mul_le_mul_pNorm_one (le_trans (by decide : 1 ≤ 2) hp) z w)
    (mul_le_mul_of_nonneg_left (pNorm_pow_le_prod_pow_two hp z) (pow_nonneg (pNorm_nonneg 1 w) p))

/-- Finite-dimensional $\ell^1$-norm submultiplicativity on $\mathcal{G}_{3,d}$. -/
theorem finite_pNorm_one_mul_le {d : ℕ} (z w : FiniteTernaryGrassmann d) :
    pNorm 1 (z * w) ≤ pNorm 1 z * pNorm 1 w := pNorm_one_mul_le z w

/-- Finite-dimensional specialization of the left product $p$-norm bound on $\mathcal{G}_{3,d}$. -/
theorem finite_pNorm_pow_mul_le_left {d p : ℕ} (hp : 2 ≤ p) (z w : FiniteTernaryGrassmann d) :
    pNorm (p : ℝ) (z * w) ^ p ≤
      pNorm 1 z ^ p * pNorm ((2 ^ (p - 1) : ℕ) : ℝ) w *
        ∏ k ∈ Finset.Icc 1 (p - 1), pNorm ((2 ^ k : ℕ) : ℝ) w :=
  pNorm_pow_mul_le_left hp z w

/-- Finite-dimensional specialization of the right product $p$-norm bound on $\mathcal{G}_{3,d}$. -/
theorem finite_pNorm_pow_mul_le_right {d p : ℕ} (hp : 2 ≤ p) (z w : FiniteTernaryGrassmann d) :
    pNorm (p : ℝ) (z * w) ^ p ≤
      pNorm 1 w ^ p * pNorm ((2 ^ (p - 1) : ℕ) : ℝ) z *
        ∏ k ∈ Finset.Icc 1 (p - 1), pNorm ((2 ^ k : ℕ) : ℝ) z :=
  pNorm_pow_mul_le_right hp z w

/-! ### Completions $\overline{\mathcal{G}}_3^{(p)}$ -/

/-- The $\ell^p$-completion $\overline{\mathcal{G}}_3^{(p)}$ of $\mathcal{G}_3$. -/
abbrev TernaryCompletion (p : ℝ≥0∞) : Type := lp (fun _ : TernaryIndex ℕ ↦ ℂ) p

/-- Every element of `InfiniteTernaryGrassmann` has `Memℓp` coefficients for `1 ≤ p`. -/
theorem memℓp_coeff {p : ℝ≥0∞} (hp : 1 ≤ p) (z : InfiniteTernaryGrassmann) :
    Memℓp (fun ν : TernaryIndex ℕ ↦ z.coeff ν) p := by
  refine (memℓp_zero ?_).of_exponent_ge (le_trans zero_le_one hp)
  have hfin : ({ν : TernaryIndex ℕ | z.coeff ν ≠ 0} : Set (TernaryIndex ℕ)) =
      (z.toFinsupp.support : Set (TernaryIndex ℕ)) := by ext ν; simp [TernaryGrassmann.coeff_def]
  rw [hfin]; exact z.toFinsupp.support.finite_toSet

/-- Canonical linear embedding $\mathcal{G}_3 \hookrightarrow \overline{\mathcal{G}}_3^{(p)}$. -/
def embedToCompletion (p : ℝ≥0∞) (hp : 1 ≤ p) :
    InfiniteTernaryGrassmann →ₗ[ℂ] TernaryCompletion p where
  toFun z := ⟨fun ν ↦ z.coeff ν, memℓp_coeff hp z⟩
  map_add' z w := by ext ν; exact TernaryGrassmann.coeff_add z w ν
  map_smul' c z := by ext ν; exact TernaryGrassmann.coeff_smul c z ν

@[simp] theorem embedToCompletion_apply (p : ℝ≥0∞) (hp : 1 ≤ p)
    (z : InfiniteTernaryGrassmann) (ν : TernaryIndex ℕ) :
    embedToCompletion p hp z ν = z.coeff ν := by rfl

theorem embedToCompletion_basis (p : ℝ≥0∞) (hp : 1 ≤ p) (ν : TernaryIndex ℕ) :
    embedToCompletion p hp (TernaryGrassmann.basis ν) = lp.single p ν (1 : ℂ) := by
  ext μ; rw [embedToCompletion_apply, TernaryGrassmann.coeff_basis, lp.single_apply]
  by_cases h : μ = ν
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The embedding `embedToCompletion` is injective. -/
theorem embedToCompletion_injective (p : ℝ≥0∞) (hp : 1 ≤ p) :
    Function.Injective (embedToCompletion p hp) := fun _ _ h ↦
  TernaryGrassmann.ext fun ν ↦ congrFun (congrArg Subtype.val h) ν

/-- For `1 ≤ p < ∞`, `embedToCompletion` preserves the $p$-norm. -/
theorem norm_embedToCompletion {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (z : InfiniteTernaryGrassmann) : ‖embedToCompletion p hp z‖ = pNorm p.toReal z := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rw [lp.norm_eq_tsum_rpow hp0, pNorm_def, one_div]; congr 1
  refine tsum_eq_sum fun ν hnot ↦ ?_
  simp [coeff_eq_zero_of_notMem_support hnot, Real.zero_rpow hp0.ne']

/-- For `1 ≤ p < ∞`, the algebraic ternary Grassmann algebra embeds densely into
$\overline{\mathcal{G}}_3^{(p)}$. -/
theorem denseRange_embedToCompletion (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    DenseRange (embedToCompletion p Fact.out) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single hp_top f) (Filter.Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ ν ∈ s, f ν • TernaryGrassmann.basis ν, ?_⟩
  rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, embedToCompletion_basis]; ext μ
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, lp.single_apply]
  by_cases h : μ = ν
  · subst h; simp
  · simp [h]

/-! ### Banach algebra $\overline{\mathcal{G}}_3^{(1)}$ -/

/-- The $\ell^1$-completion $\overline{\mathcal{G}}_3^{(1)}$ equipped with its ternary Grassmann
Banach algebra structure. -/
@[ext]
structure TernaryBanachAlgebra where
  /-- Construct an element of `TernaryBanachAlgebra` from an $\ell^1$ sequence. -/
  ofLp ::
  /-- The underlying $\ell^1$ sequence in `TernaryCompletion 1`. -/
  toLp : TernaryCompletion 1

namespace TernaryBanachAlgebra

/-- Finite partial-sum bound for ternary convolution of two $\ell^1$ sequences. -/
private theorem sum_norm_ternaryConv_le (f g : TernaryCompletion 1)
    (S : Finset (TernaryIndex ℕ)) :
    ∑ γ ∈ S, ‖ternaryConv f g γ‖ ≤ ‖f‖ * ‖g‖ := by
  classical
  let T : Finset (TernaryIndex ℕ) := S.biUnion TernaryIndex.leFinset
  let zf : InfiniteTernaryGrassmann := TernaryGrassmann.ofFinsupp <|
    Finsupp.onFinset T (fun ν ↦ if ν ∈ T then f ν else 0)
      fun ν hν ↦ by by_contra hnot; exact hν (by simp [hnot])
  let zg : InfiniteTernaryGrassmann := TernaryGrassmann.ofFinsupp <|
    Finsupp.onFinset T (fun μ ↦ if μ ∈ T then g μ else 0)
      fun μ hμ ↦ by by_contra hnot; exact hμ (by simp [hnot])
  have hzf : ∀ ν ∈ T, zf.coeff ν = f ν := fun ν hν ↦ by simp [zf, hν]
  have hzg : ∀ μ ∈ T, zg.coeff μ = g μ := fun μ hμ ↦ by simp [zg, hμ]
  have heq : ∀ γ ∈ S, ternaryConv f g γ = (zf * zg).coeff γ := fun γ hγS ↦ by
    rw [coeff_mul_eq_ternaryConv]
    exact ternaryConv_eq_of_eq_on_le
      (fun ν hν ↦
        (hzf ν (Finset.mem_biUnion.mpr ⟨γ, hγS, TernaryIndex.mem_leFinset_iff.mpr hν⟩)).symm)
      (fun μ hμ ↦
        (hzg μ (Finset.mem_biUnion.mpr ⟨γ, hγS, TernaryIndex.mem_leFinset_iff.mpr hμ⟩)).symm)
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have hzf_le : pNorm 1 zf ≤ ‖f‖ := by
    have hsub : zf.toFinsupp.support ⊆ T := fun ν hν ↦ by
      by_contra hnot; exact Finsupp.mem_support_iff.mp hν (by simp [zf, hnot])
    rw [pNorm_eq_sum_of_subset zero_lt_one hsub]
    calc
      (∑ ν ∈ T, ‖zf.coeff ν‖ ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ = ∑ ν ∈ T, ‖f ν‖ := by
        simp only [Real.rpow_one, inv_one]; exact Finset.sum_congr rfl fun ν hν ↦ by rw [hzf ν hν]
      _ ≤ ‖f‖ := by simpa using lp.sum_rpow_le_norm_rpow h1 f T
  have hzg_le : pNorm 1 zg ≤ ‖g‖ := by
    have hsub : zg.toFinsupp.support ⊆ T := fun μ hμ ↦ by
      by_contra hnot; exact Finsupp.mem_support_iff.mp hμ (by simp [zg, hnot])
    rw [pNorm_eq_sum_of_subset zero_lt_one hsub]
    calc
      (∑ μ ∈ T, ‖zg.coeff μ‖ ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ = ∑ μ ∈ T, ‖g μ‖ := by
        simp only [Real.rpow_one, inv_one]; exact Finset.sum_congr rfl fun μ hμ ↦ by rw [hzg μ hμ]
      _ ≤ ‖g‖ := by simpa using lp.sum_rpow_le_norm_rpow h1 g T
  calc
    ∑ γ ∈ S, ‖ternaryConv f g γ‖
      = ∑ γ ∈ S, ‖(zf * zg).coeff γ‖ := Finset.sum_congr rfl fun γ hγ ↦ by rw [heq γ hγ]
    _ ≤ ∑ γ ∈ (zf * zg).toFinsupp.support ∪ S, ‖(zf * zg).coeff γ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _
    _ = pNorm 1 (zf * zg) := by
        rw [pNorm_one_eq_sum]; symm
        refine Finset.sum_subset Finset.subset_union_left fun γ _ hnot ↦ ?_
        rw [coeff_eq_zero_of_notMem_support hnot, norm_zero]
    _ ≤ pNorm 1 zf * pNorm 1 zg := pNorm_one_mul_le zf zg
    _ ≤ ‖f‖ * ‖g‖ := mul_le_mul hzf_le hzg_le (pNorm_nonneg 1 zg) (norm_nonneg f)

/-- Ternary convolution preserves `Memℓp · 1`. -/
theorem memℓp_ternaryConv (f g : TernaryCompletion 1) : Memℓp (ternaryConv f g) 1 :=
  memℓp_gen' (C := ‖f‖ * ‖g‖) fun S ↦ by simpa using sum_norm_ternaryConv_le f g S

/-- Underlying $\ell^1$ ternary convolution product. -/
def mulLp (f g : TernaryCompletion 1) : TernaryCompletion 1 :=
  ⟨ternaryConv f g, memℓp_ternaryConv f g⟩

theorem norm_mulLp_le (f g : TernaryCompletion 1) : ‖mulLp f g‖ ≤ ‖f‖ * ‖g‖ :=
  lp.norm_le_of_forall_sum_le (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun S ↦ by
      simpa [mulLp] using sum_norm_ternaryConv_le f g S

theorem toLp_injective : Function.Injective toLp := fun _ _ h ↦ TernaryBanachAlgebra.ext h

instance instZero : Zero TernaryBanachAlgebra := ⟨ofLp 0⟩
instance instOne : One TernaryBanachAlgebra := ⟨ofLp (lp.single 1 0 1)⟩
instance instAdd : Add TernaryBanachAlgebra := ⟨fun f g ↦ ofLp (f.toLp + g.toLp)⟩
instance instNeg : Neg TernaryBanachAlgebra := ⟨fun f ↦ ofLp (-f.toLp)⟩
instance instSub : Sub TernaryBanachAlgebra := ⟨fun f g ↦ ofLp (f.toLp - g.toLp)⟩
instance instMul : Mul TernaryBanachAlgebra := ⟨fun f g ↦ ofLp (mulLp f.toLp g.toLp)⟩
instance instSMulNat : SMul ℕ TernaryBanachAlgebra := ⟨fun n f ↦ ofLp (n • f.toLp)⟩
instance instSMulInt : SMul ℤ TernaryBanachAlgebra := ⟨fun k f ↦ ofLp (k • f.toLp)⟩
instance instSMulComplex : SMul ℂ TernaryBanachAlgebra := ⟨fun c f ↦ ofLp (c • f.toLp)⟩
instance instInhabited : Inhabited TernaryBanachAlgebra := ⟨0⟩

@[simp] theorem toLp_ofLp (f : TernaryCompletion 1) : (ofLp f).toLp = f := by rfl
@[simp] theorem ofLp_toLp (f : TernaryBanachAlgebra) : ofLp f.toLp = f := by rfl
@[simp] theorem toLp_zero : (0 : TernaryBanachAlgebra).toLp = 0 := by rfl
@[simp] theorem toLp_one : (1 : TernaryBanachAlgebra).toLp = lp.single 1 0 1 := by rfl
@[simp] theorem toLp_add (f g : TernaryBanachAlgebra) : (f + g).toLp = f.toLp + g.toLp := by rfl
@[simp] theorem toLp_neg (f : TernaryBanachAlgebra) : (-f).toLp = -f.toLp := by rfl
@[simp] theorem toLp_sub (f g : TernaryBanachAlgebra) : (f - g).toLp = f.toLp - g.toLp := by rfl
@[simp] theorem toLp_smul (c : ℂ) (f : TernaryBanachAlgebra) :
    (c • f).toLp = c • f.toLp := by rfl
@[simp] theorem toLp_mul_apply (f g : TernaryBanachAlgebra) (γ : TernaryIndex ℕ) :
    (f * g).toLp γ = ternaryConv f.toLp g.toLp γ := by rfl

private theorem coeFn_lp_single_one_zero :
    ⇑(lp.single (E := fun _ : TernaryIndex ℕ ↦ ℂ) 1 0 1) = oneSeq := by
  funext ν; rw [lp.single_apply, oneSeq_apply]
  by_cases h : ν = 0
  · subst h; simp
  · simp [h]

instance instRing : Ring TernaryBanachAlgebra where
  add_assoc _ _ _ := toLp_injective (add_assoc _ _ _)
  zero_add _ := toLp_injective (zero_add _)
  add_zero _ := toLp_injective (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := toLp_injective (zero_smul ℕ _)
  nsmul_succ n f := toLp_injective (succ_nsmul f.toLp n)
  zsmul := (· • ·)
  zsmul_zero' _ := toLp_injective (zero_smul ℤ _)
  zsmul_succ' n f := toLp_injective (SubNegMonoid.zsmul_succ' n f.toLp)
  zsmul_neg' n f := toLp_injective (SubNegMonoid.zsmul_neg' n f.toLp)
  neg_add_cancel _ := toLp_injective (neg_add_cancel _)
  sub_eq_add_neg _ _ := toLp_injective (sub_eq_add_neg _ _)
  add_comm _ _ := toLp_injective (add_comm _ _)
  left_distrib f g h := by
    ext γ; simp only [toLp_mul_apply, toLp_add, lp.coeFn_add, Pi.add_apply, ternaryConv_add_right]
  right_distrib f g h := by
    ext γ; simp only [toLp_mul_apply, toLp_add, lp.coeFn_add, Pi.add_apply, ternaryConv_add_left]
  zero_mul f := by
    ext γ
    simp only [toLp_mul_apply, toLp_zero, lp.coeFn_zero, Pi.zero_apply, ternaryConv_zero_left]
  mul_zero f := by
    ext γ
    simp only [toLp_mul_apply, toLp_zero, lp.coeFn_zero, Pi.zero_apply, ternaryConv_zero_right]
  mul_assoc f g h := by ext γ; exact ternaryConv_assoc f.toLp g.toLp h.toLp γ
  one_mul f := by
    ext γ; simp only [toLp_mul_apply, toLp_one, coeFn_lp_single_one_zero, ternaryConv_one_left]
  mul_one f := by
    ext γ; simp only [toLp_mul_apply, toLp_one, coeFn_lp_single_one_zero, ternaryConv_one_right]

instance instModuleComplex : Module ℂ TernaryBanachAlgebra where
  one_smul _ := toLp_injective (one_smul _ _)
  mul_smul _ _ _ := toLp_injective (mul_smul _ _ _)
  smul_zero _ := toLp_injective (smul_zero _)
  smul_add _ _ _ := toLp_injective (smul_add _ _ _)
  add_smul _ _ _ := toLp_injective (add_smul _ _ _)
  zero_smul _ := toLp_injective (zero_smul _ _)

instance instAlgebraComplex : Algebra ℂ TernaryBanachAlgebra :=
  Algebra.ofModule
    (fun c f g ↦ by
      ext γ
      simp only [toLp_mul_apply, toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        ternaryConv_smul_left])
    (fun c f g ↦ by
      ext γ
      simp only [toLp_mul_apply, toLp_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        ternaryConv_smul_right])

/-- Underlying additive homomorphism `TernaryBanachAlgebra →+ TernaryCompletion 1`. -/
def toLpAddMonoidHom : TernaryBanachAlgebra →+ TernaryCompletion 1 where
  toFun := toLp
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toLpAddMonoidHom_apply (f : TernaryBanachAlgebra) :
    toLpAddMonoidHom f = f.toLp := by rfl

instance instNormedAddCommGroup : NormedAddCommGroup TernaryBanachAlgebra :=
  NormedAddCommGroup.induced TernaryBanachAlgebra (TernaryCompletion 1)
    toLpAddMonoidHom (fun _ _ h ↦ toLp_injective (by simpa using h))

@[simp] theorem norm_def (f : TernaryBanachAlgebra) : ‖f‖ = ‖f.toLp‖ := by rfl

instance instNormedRing : NormedRing TernaryBanachAlgebra where
  dist_eq x y := by
    change dist x.toLp y.toLp = ‖(-x + y).toLp‖
    rw [dist_eq_norm, toLp_add, toLp_neg, neg_add_eq_sub, norm_sub_rev]
  norm_mul_le f g := by
    change ‖mulLp f.toLp g.toLp‖ ≤ ‖f.toLp‖ * ‖g.toLp‖
    exact norm_mulLp_le f.toLp g.toLp

instance instNormOneClass : NormOneClass TernaryBanachAlgebra where
  norm_one := by
    rw [norm_def, toLp_one, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one]

instance instNormedSpaceComplex : NormedSpace ℂ TernaryBanachAlgebra where
  norm_smul_le c f := by rw [norm_def, toLp_smul, norm_def]; exact norm_smul_le c f.toLp

instance instNormedAlgebraComplex : NormedAlgebra ℂ TernaryBanachAlgebra where
  norm_smul_le c f := norm_smul_le c f

/-- Canonical isometric linear equivalence `TernaryBanachAlgebra ≃ₗᵢ[ℂ] TernaryCompletion 1`. -/
def toLpEquiv : TernaryBanachAlgebra ≃ₗᵢ[ℂ] TernaryCompletion 1 where
  toFun := toLp
  invFun := ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem toLpEquiv_apply (f : TernaryBanachAlgebra) : toLpEquiv f = f.toLp := by rfl
@[simp] theorem toLpEquiv_symm_apply (f : TernaryCompletion 1) :
    toLpEquiv.symm f = ofLp f := by rfl

instance instCompleteSpace : CompleteSpace TernaryBanachAlgebra :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq (fun n ↦ (u n).toLp) :=
      toLpEquiv.isometry.uniformContinuous.comp_cauchySeq hu
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨ofLp l, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero] at hl ⊢; exact hl

/-- Canonical algebra embedding $\mathcal{G}_3 \hookrightarrow \overline{\mathcal{G}}_3^{(1)}$. -/
def embedToBanachAlgebra : InfiniteTernaryGrassmann →ₐ[ℂ] TernaryBanachAlgebra where
  toFun z := ofLp (embedToCompletion 1 le_rfl z)
  map_one' := by
    ext ν; simp only [embedToCompletion_apply, TernaryGrassmann.coeff_one, toLp_one,
      coeFn_lp_single_one_zero, oneSeq_apply]
  map_mul' z w := by
    ext γ; simp only [toLp_mul_apply, embedToCompletion_apply]
    exact coeff_mul_eq_ternaryConv z w γ
  map_zero' := by ext ν; simp
  map_add' z w := by ext ν; simp
  commutes' c := by
    ext ν; simp only [Algebra.algebraMap_eq_smul_one, embedToCompletion_apply,
      TernaryGrassmann.coeff_smul, TernaryGrassmann.coeff_one, toLp_smul, toLp_one,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, coeFn_lp_single_one_zero, oneSeq_apply]

@[simp] theorem embedToBanachAlgebra_toLp (z : InfiniteTernaryGrassmann) :
    (embedToBanachAlgebra z).toLp = embedToCompletion 1 le_rfl z := by rfl

theorem embedToBanachAlgebra_injective : Function.Injective embedToBanachAlgebra :=
  fun _ _ h ↦ embedToCompletion_injective 1 le_rfl (congrArg toLp h)

theorem norm_embedToBanachAlgebra (z : InfiniteTernaryGrassmann) :
    ‖embedToBanachAlgebra z‖ = pNorm 1 z := by
  rw [norm_def, embedToBanachAlgebra_toLp]
  simpa using norm_embedToCompletion (p := 1) le_rfl ENNReal.one_ne_top z

theorem denseRange_embedToBanachAlgebra : DenseRange embedToBanachAlgebra := by
  have hcomp : (embedToBanachAlgebra : InfiniteTernaryGrassmann → TernaryBanachAlgebra) =
      toLpEquiv.symm ∘ embedToCompletion 1 le_rfl := rfl
  rw [hcomp]
  exact DenseRange.comp toLpEquiv.symm.surjective.denseRange
    (denseRange_embedToCompletion 1 ENNReal.one_ne_top) toLpEquiv.symm.continuous

end TernaryBanachAlgebra

/-! ### Ternary Fock space $\overline{\mathcal{G}}_3^{(2)}$ (``) -/

/-- The Hilbert space (ternary Fock space) $\overline{\mathcal{G}}_3^{(2)}$. -/
abbrev TernaryFockSpace : Type := TernaryCompletion 2

/-- Mathlib's inner product on `TernaryCompletion 2` (conjugate-linear in the first argument). -/
theorem inner_ternaryCompletionTwo_eq_tsum (z w : TernaryCompletion 2) :
    ⟪z, w⟫_ℂ = ∑' ν : TernaryIndex ℕ, star (z ν) * w ν := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun ν ↦ ?_
  rw [RCLike.inner_apply, mul_comm, Complex.star_def]

/-- The paper's $\ell^2$-inner product ``
$\langle z, w \rangle = \sum_\nu z_\nu \overline{w_\nu}$ (linear in the first argument,
conjugate-linear in the second) equals Mathlib's swapped inner product `⟪w, z⟫_ℂ`. -/
theorem paperInner_eq_inner_swap (z w : TernaryCompletion 2) :
    ∑' ν : TernaryIndex ℕ, z ν * star (w ν) = ⟪w, z⟫_ℂ := by
  rw [inner_ternaryCompletionTwo_eq_tsum]; exact tsum_congr fun _ ↦ mul_comm _ _

/-! ### Pseudo-conjugation on $\overline{\mathcal{G}}_3^{(p)}$ (``) -/

/-- Coordinatewise formula for pseudo-conjugation on coefficient sequences
``. -/
def pseudoConjSeq {ι : Type*} [LinearOrder ι] (f : TernaryIndex ι → ℂ)
    (ν : TernaryIndex ι) : ℂ :=
  if h : ν.IsEven then
    let μ := TernaryIndex.halfOfIsEven h
    TernaryIndex.sigma μ μ * star (f μ)
  else 0

theorem norm_pseudoConjSeq_apply {ι : Type*} [LinearOrder ι] (f : TernaryIndex ι → ℂ)
    (ν : TernaryIndex ι) :
    ‖pseudoConjSeq f ν‖ =
      if h : ν.IsEven then ‖f (TernaryIndex.halfOfIsEven h)‖ else 0 := by
  simp only [pseudoConjSeq]; split_ifs with h
  · rw [norm_mul, TernaryIndex.norm_sigma_of_canAdd
      (TernaryIndex.canAdd_self_of_isBinary (TernaryIndex.isBinary_halfOfIsEven h)),
      one_mul, norm_star]
  · simp

/-- `pseudoConjSeq` agrees with `TernaryGrassmann.pseudoConj` on algebraic elements. -/
theorem coeff_pseudoConj_eq_pseudoConjSeq {ι : Type*} [LinearOrder ι]
    (z : TernaryGrassmann ι) (ν : TernaryIndex ι) :
    (TernaryGrassmann.pseudoConj z).coeff ν = pseudoConjSeq z.coeff ν := by
  rw [TernaryGrassmann.pseudoConj_def, Finsupp.sum, TernaryGrassmann.coeff_sum]
  simp only [pseudoConjSeq]
  by_cases heven : ν.IsEven
  · simp only [heven, ↓reduceDIte]
    set μ₀ := TernaryIndex.halfOfIsEven heven
    have hbin₀ : μ₀.IsBinary := TernaryIndex.isBinary_halfOfIsEven heven
    have heq_of_double : ∀ {μ : TernaryIndex ι} (hbin : μ.IsBinary),
        TernaryIndex.doubleOfIsBinary hbin = ν → μ = μ₀ := fun hbin hdb ↦ by
      ext i; have hi := DFunLike.congr_fun hdb i; rw [TernaryIndex.doubleOfIsBinary_apply] at hi
      rw [TernaryIndex.toFinsupp_apply, TernaryIndex.toFinsupp_apply,
        TernaryIndex.halfOfIsEven_apply, ← hi]; omega
    by_cases hmem : μ₀ ∈ z.toFinsupp.support
    · rw [Finset.sum_eq_single μ₀]
      · simp only [hbin₀, ↓reduceDIte]
        rw [TernaryGrassmann.coeff_smul, TernaryGrassmann.coeff_basis,
          TernaryIndex.doubleOfIsBinary_halfOfIsEven,
          ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim, mul_one, mul_comm,
          TernaryGrassmann.coeff_def]
      · intro μ _ hne; split_ifs with hbin
        · rw [TernaryGrassmann.coeff_smul, TernaryGrassmann.coeff_basis]
          simp [show TernaryIndex.doubleOfIsBinary hbin ≠ ν from
            fun hdb ↦ hne (heq_of_double hbin hdb)]
        · exact TernaryGrassmann.coeff_zero _
      · intro hnot; exact (hnot hmem).elim
    · rw [coeff_eq_zero_of_notMem_support hmem, star_zero, mul_zero]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_; split_ifs with hbin
      · rw [TernaryGrassmann.coeff_smul, TernaryGrassmann.coeff_basis]
        simp [show TernaryIndex.doubleOfIsBinary hbin ≠ ν from
          fun hdb ↦ hmem ((heq_of_double hbin hdb) ▸ hμ)]
      · exact TernaryGrassmann.coeff_zero _
  · simp only [heven, ↓reduceDIte]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_; split_ifs with hbin
    · rw [TernaryGrassmann.coeff_smul, TernaryGrassmann.coeff_basis]
      simp [show TernaryIndex.doubleOfIsBinary hbin ≠ ν from
        fun hdb ↦ heven (hdb ▸ TernaryIndex.isEven_doubleOfIsBinary hbin)]
    · exact TernaryGrassmann.coeff_zero _

private theorem sum_norm_pseudoConjSeq_rpow_le {p : ℝ≥0∞} (hp : 0 < p.toReal)
    (w : TernaryCompletion p) (S : Finset (TernaryIndex ℕ)) :
    ∑ ν ∈ S, ‖pseudoConjSeq w ν‖ ^ p.toReal ≤ ‖w‖ ^ p.toReal := by
  let half : TernaryIndex ℕ → TernaryIndex ℕ := fun ν ↦
    if h : ν.IsEven then TernaryIndex.halfOfIsEven h else 0
  have hinj : Set.InjOn half (S.filter TernaryIndex.IsEven : Set (TernaryIndex ℕ)) := by
    intro ν₁ h₁ ν₂ h₂ hfeq
    have he1 : ν₁.IsEven := (Finset.mem_filter.mp h₁).2
    have he2 : ν₂.IsEven := (Finset.mem_filter.mp h₂).2
    simp only [half, he1, he2, ↓reduceDIte] at hfeq
    calc
      ν₁ = TernaryIndex.doubleOfIsBinary (TernaryIndex.isBinary_halfOfIsEven he1) :=
        (TernaryIndex.doubleOfIsBinary_halfOfIsEven he1).symm
      _ = TernaryIndex.doubleOfIsBinary (TernaryIndex.isBinary_halfOfIsEven he2) := by
        ext i; simp [hfeq]
      _ = ν₂ := TernaryIndex.doubleOfIsBinary_halfOfIsEven he2
  have h1 :
      ∑ ν ∈ S, ‖pseudoConjSeq w ν‖ ^ p.toReal =
        ∑ ν ∈ S.filter TernaryIndex.IsEven, ‖w (half ν)‖ ^ p.toReal := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [norm_pseudoConjSeq_apply]; split_ifs with h
    · simp [half, h]
    · exact Real.zero_rpow hp.ne'
  rw [h1, ← Finset.sum_image (f := fun μ ↦ ‖w μ‖ ^ p.toReal) hinj]
  exact lp.sum_rpow_le_norm_rpow hp w _

/-- `pseudoConjSeq` preserves `Memℓp · p` for `1 ≤ p`. -/
theorem memℓp_pseudoConjSeq {p : ℝ≥0∞} (hp : 1 ≤ p) (w : TernaryCompletion p) :
    Memℓp (pseudoConjSeq w) p := by
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hp_top : p = ⊤
  · subst hp_top
    refine memℓp_infty ⟨‖w‖, ?_⟩
    rintro _ ⟨ν, rfl⟩; dsimp only; rw [norm_pseudoConjSeq_apply]; split_ifs with h
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero w _
    · exact lp.norm_nonneg' w
  · exact memℓp_gen' fun S ↦
      sum_norm_pseudoConjSeq_rpow_le (ENNReal.toReal_pos hp_ne hp_top) w S

/-- Pseudo-conjugation extended to the completion $\overline{\mathcal{G}}_3^{(p)}$
(``). -/
def pseudoConjCompletion (p : ℝ≥0∞) (hp : 1 ≤ p) (w : TernaryCompletion p) :
    TernaryCompletion p :=
  ⟨pseudoConjSeq w, memℓp_pseudoConjSeq hp w⟩

@[simp] theorem pseudoConjCompletion_apply (p : ℝ≥0∞) (hp : 1 ≤ p)
    (w : TernaryCompletion p) (ν : TernaryIndex ℕ) :
    pseudoConjCompletion p hp w ν = pseudoConjSeq w ν := by rfl

/-- `pseudoConjCompletion` extends `TernaryGrassmann.pseudoConj` along `embedToCompletion`. -/
theorem pseudoConjCompletion_embedToCompletion (p : ℝ≥0∞) (hp : 1 ≤ p)
    (z : InfiniteTernaryGrassmann) :
    pseudoConjCompletion p hp (embedToCompletion p hp z) =
      embedToCompletion p hp (TernaryGrassmann.pseudoConj z) := by
  ext ν; exact (coeff_pseudoConj_eq_pseudoConjSeq z ν).symm

/-- `pseudoConjCompletion` is contractive on $\overline{\mathcal{G}}_3^{(p)}$. -/
theorem norm_pseudoConjCompletion_le (p : ℝ≥0∞) (hp : 1 ≤ p) (w : TernaryCompletion p) :
    ‖pseudoConjCompletion p hp w‖ ≤ ‖w‖ := by
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hp_top : p = ⊤
  · subst hp_top
    refine lp.norm_le_of_forall_le (lp.norm_nonneg' w) fun ν ↦ ?_
    rw [pseudoConjCompletion_apply, norm_pseudoConjSeq_apply]; split_ifs with h
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero w _
    · exact lp.norm_nonneg' w
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
    exact lp.norm_le_of_forall_sum_le hp0 (lp.norm_nonneg' w)
      (sum_norm_pseudoConjSeq_rpow_le hp0 w)

end
end
end Papers.arxiv_2103_11449
