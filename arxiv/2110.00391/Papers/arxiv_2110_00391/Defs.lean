module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Kim Thang, Christoph Durr, "Online
   Primal-Dual Algorithms with Predictions for Packing Problems", arXiv:2110.00391,
   https://arxiv.org/abs/2110.00391. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing Problem Definitions, Multilinear Extension, and Local Smoothness

Core definitions and foundational properties for the fractional non-linear packing problem with
predictions from Nguyen Kim Thang and Christoph Durr, *Online Primal-Dual Algorithms with
Predictions for Packing Problems* (`arXiv:2110.00391`, Sections 1 and 2).

## Main definitions

* `Papers.arxiv_2110_00391.indicatorVec`: characteristic vector `1_S : E → ℝ` of a finite set `S`.
* `Papers.arxiv_2110_00391.prodDist`: independent product distribution
  `z_S = (∏ e ∈ S, x e) * (∏ e ∉ S, (1 - x e))`.
* `Papers.arxiv_2110_00391.multilinearExt`: multilinear extension `F : (E → ℝ) → ℝ` of a set
  function `f : Finset E → ℝ`, defined directly via `Cslib.BitString.multilinearExtension`.
* `Papers.arxiv_2110_00391.partialDeriv`: partial derivative `∂F/∂x_e` along coordinate `e`.
* `Papers.arxiv_2110_00391.IsLocallySmooth`: `(λ, μ)`-local smoothness
  (`def:max-local-smooth`, `main.tex:224-233`).
* `Papers.arxiv_2110_00391.IsPackingFeasible`, `IsConfigPrimalFeasible`, `IsConfigDualFeasible`:
  fractional packing constraints and the configuration LP / dual LP (`main.tex:384-401`).
* `Papers.arxiv_2110_00391.rowSparsity`, `rowDivergence`, `scalingRatio`: row sparsity `d`,
  divergence `ρ`, and scaling factor `r(η)` (`main.tex:254-261`).
* `Papers.arxiv_2110_00391.PackingInstance`, `AgreeOnPrefix`, `OnlinePackingAlg`: causal online
  fractional packing model (`main.tex:168-200`).

## Main results

* `multilinearExt_eq_sum`, `multilinearExt_indicatorVec`, `multilinearExt_monotone`,
  `differentiable_multilinearExt`, `hasDerivAt_multilinearExt_update`,
  `hasDerivAt_multilinearExt_comp`, `partialDeriv_multilinearExt`: analytic and combinatorial API
  of the multilinear extension.
* `sum_prodDist_eq_one`, `sum_prodDist_mem_eq`, `isConfigPrimalFeasible_prodDist`: soundness of
  the product-distribution completion `(x, z)` (`main.tex:677-684`).
* `config_weak_duality`: weak duality for the configuration LP (`main.tex:384-401`).
-/

public section

namespace Papers.arxiv_2110_00391

section IndicatorVec

variable {E : Type*} [DecidableEq E]

/-- Characteristic vector `1_S : E → ℝ` of a subset `S : Finset E`. -/
def indicatorVec (S : Finset E) : E → ℝ :=
  fun e ↦ if e ∈ S then 1 else 0

@[simp]
theorem indicatorVec_of_mem {S : Finset E} {e : E} (he : e ∈ S) :
    indicatorVec S e = 1 := by
  simp [indicatorVec, he]

@[simp]
theorem indicatorVec_of_notMem {S : Finset E} {e : E} (he : e ∉ S) :
    indicatorVec S e = 0 := by
  simp [indicatorVec, he]

theorem indicatorVec_mem_Icc (S : Finset E) (e : E) :
    indicatorVec S e ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases he : e ∈ S <;> simp [indicatorVec, he]

end IndicatorVec

section MultilinearExtension

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Independent product distribution `z_S = (∏ e ∈ S, x e) * (∏ e ∈ Sᶜ, (1 - x e))` on subsets
`S : Finset E` induced by `x : E → ℝ` (`main.tex:500-502`). -/
def prodDist (x : E → ℝ) (S : Finset E) : ℝ :=
  (∏ e ∈ S, x e) * ∏ e ∈ Sᶜ, (1 - x e)

theorem prodDist_eq_prod_ite (x : E → ℝ) (S : Finset E) :
    prodDist x S = ∏ e : E, if e ∈ S then x e else 1 - x e := by
  rw [prodDist, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)
    (fun e ↦ if e ∈ S then x e else 1 - x e)]
  congr 1
  · refine Finset.prod_congr ?_ fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
    ext e; simp
  · refine Finset.prod_congr ?_ fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
    ext e; simp [Finset.mem_compl]

theorem prodDist_nonneg {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (S : Finset E) :
    0 ≤ prodDist x S := by
  rw [prodDist_eq_prod_ite]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs
  · exact (hx e).1
  · linarith [(hx e).2]

theorem prodDist_indicatorVec (S T : Finset E) :
    prodDist (indicatorVec S) T = if T = S then 1 else 0 := by
  rw [prodDist_eq_prod_ite]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun e _ ↦ by by_cases he : e ∈ T <;> simp [indicatorVec, he]
  · have hne : ∃ e, (e ∈ T) ≠ (e ∈ S) := by
      by_contra hall
      push Not at hall
      exact h (Finset.ext fun e ↦ iff_of_eq (hall e))
    obtain ⟨e, he⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    by_cases hT : e ∈ T <;> by_cases hS : e ∈ S <;> simp_all [indicatorVec]

/-- Bijection between subsets `S : Finset E` and bit-vectors `E → Bool`. -/
def finsetEquivBitString : Finset E ≃ (E → Bool) where
  toFun S e := decide (e ∈ S)
  invFun b := Finset.univ.filter (fun e ↦ b e = true)
  left_inv S := by ext e; simp
  right_inv b := by ext e; simp

/-- Multilinear extension `F : (E → ℝ) → ℝ` of a set function `f : Finset E → ℝ`, defined by
evaluating `Cslib.BitString.multilinearExtension` (`main.tex:177-180, 217-220`). -/
noncomputable def multilinearExt (f : Finset E → ℝ) (x : E → ℝ) : ℝ :=
  MvPolynomial.eval x
    (Cslib.BitString.multilinearExtension (fun b : E → Bool ↦ f (finsetEquivBitString.symm b)))

theorem multilinearExt_eq_sum (f : Finset E → ℝ) (x : E → ℝ) :
    multilinearExt f x = ∑ S : Finset E, prodDist x S * f S := by
  rw [multilinearExt, Cslib.BitString.eval_multilinearExtension_eq_sum]
  refine (Fintype.sum_equiv finsetEquivBitString.symm _ _ fun b ↦ ?_).trans rfl
  rw [Cslib.BitString.eval_indicatorPoly_apply, prodDist_eq_prod_ite, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp [finsetEquivBitString]

/-- Agreement of the multilinear extension `F` with `f` on characteristic vectors `1_S`
(`main.tex:183`). -/
theorem multilinearExt_indicatorVec (f : Finset E → ℝ) (S : Finset E) :
    multilinearExt f (indicatorVec S) = f S := by
  have hbit : indicatorVec S = fun e ↦ Cslib.BitString.bitVal ℝ (finsetEquivBitString S e) := by
    ext e
    by_cases he : e ∈ S <;> simp [indicatorVec, finsetEquivBitString, he]
  rw [hbit, multilinearExt, Cslib.BitString.eval_multilinearExtension,
    Equiv.symm_apply_apply]

theorem multilinearExt_nonneg {f : Finset E → ℝ} (hf : ∀ S, 0 ≤ f S)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ multilinearExt f x := by
  rw [multilinearExt_eq_sum]
  exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (prodDist_nonneg hx S) (hf S)

/-- Total probability of the product distribution is `1` (`main.tex:678-680`). -/
theorem sum_prodDist_eq_one (x : E → ℝ) :
    ∑ S : Finset E, prodDist x S = 1 := by
  have hprod : ∏ e ∈ (Finset.univ : Finset E), (x e + (1 - x e)) = 1 :=
    Finset.prod_eq_one fun e _ ↦ by ring
  rw [← hprod, Finset.prod_add]
  refine Finset.sum_bij (fun S _ ↦ S) (fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S))
    (fun _ _ _ _ h ↦ h) (fun S _ ↦ ⟨S, Finset.mem_univ S, rfl⟩) fun S _ ↦ ?_
  rw [prodDist, Finset.compl_eq_univ_sdiff]

/-- Marginal probability of element `e` under `prodDist x` equals `x e` (`main.tex:682-683`). -/
theorem sum_prodDist_mem_eq (x : E → ℝ) (e : E) :
    ∑ S : Finset E with e ∈ S, prodDist x S = x e := by
  have hprod : ∏ e' ∈ Finset.univ.erase e, (x e' + (1 - x e')) = 1 :=
    Finset.prod_eq_one fun e' _ ↦ by ring
  have hmul : x e = x e * ∑ R ∈ (Finset.univ.erase e).powerset,
      (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) := by
    rw [← Finset.prod_add, hprod, mul_one]
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ S.erase e) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro e' he'
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1, Finset.mem_univ e'⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have he₁ : e ∈ S₁ := (Finset.mem_filter.mp hS₁).2
    have he₂ : e ∈ S₂ := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.insert_erase he₁, ← Finset.insert_erase he₂, heq]
  · intro R hR
    have hRsub := Finset.mem_powerset.mp hR
    have heR : e ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
    exact ⟨insert e R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self e R⟩,
      Finset.erase_insert heR⟩
  · intro S hS
    have heS : e ∈ S := (Finset.mem_filter.mp hS).2
    rw [prodDist, ← Finset.mul_prod_erase S x heS, mul_assoc]
    congr 2
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext e'
    by_cases h : e' = e
    · subst h; simp [heS]
    · simp [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_erase, h]

private theorem sum_prodDist_not_mem_eq (x : E → ℝ) (e : E) (g : Finset E → ℝ) :
    ∑ S : Finset E with e ∉ S, prodDist x S * g S =
      (1 - x e) * ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) * g R := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset]
    intro e' he'
    have hne : e' ≠ e := fun h ↦ (Finset.mem_filter.mp hS).2 (h ▸ he')
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e'⟩
  · intro _ _ _ _ h; exact h
  · intro R hR
    have hRsub := Finset.mem_powerset.mp hR
    have heR : e ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
    exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, heR⟩, rfl⟩
  · intro S hS
    have heS : e ∉ S := (Finset.mem_filter.mp hS).2
    have heSc : e ∈ Sᶜ := Finset.mem_compl.mpr heS
    rw [prodDist, ← Finset.mul_prod_erase Sᶜ (fun e' ↦ 1 - x e') heSc]
    have hset : Sᶜ.erase e = (Finset.univ.erase e) \ S := by
      ext e'
      by_cases h : e' = e
      · subst h; simp
      · simp [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_erase, h]
    rw [hset]
    ring

private theorem sum_prodDist_mem_mul_eq (x : E → ℝ) (e : E) (g : Finset E → ℝ) :
    ∑ S : Finset E with e ∈ S, prodDist x S * g S =
      x e * ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) * g (insert e R) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ S.erase e) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro e' he'
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1, Finset.mem_univ e'⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have he₁ : e ∈ S₁ := (Finset.mem_filter.mp hS₁).2
    have he₂ : e ∈ S₂ := (Finset.mem_filter.mp hS₂).2
    rw [← Finset.insert_erase he₁, ← Finset.insert_erase he₂, heq]
  · intro R hR
    have hRsub := Finset.mem_powerset.mp hR
    have heR : e ∉ R := fun h ↦ (Finset.mem_erase.mp (hRsub h)).1 rfl
    exact ⟨insert e R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self e R⟩,
      Finset.erase_insert heR⟩
  · intro S hS
    have heS : e ∈ S := (Finset.mem_filter.mp hS).2
    rw [Finset.insert_erase heS, prodDist, ← Finset.mul_prod_erase S x heS]
    have hset : Sᶜ = (Finset.univ.erase e) \ (S.erase e) := by
      ext e'
      by_cases h : e' = e
      · subst h; simp [heS]
      · simp [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_erase, h]
    rw [hset]
    ring

/-- Expansion of `multilinearExt f x` isolating coordinate `e`. -/
theorem multilinearExt_expand_coord (f : Finset E → ℝ) (x : E → ℝ) (e : E) :
    multilinearExt f x =
      (1 - x e) * ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) * f R +
      x e * ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) * f (insert e R) := by
  rw [multilinearExt_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset E ↦ e ∈ S),
    add_comm, sum_prodDist_not_mem_eq, sum_prodDist_mem_mul_eq]

/-- Multilinear extension is affine in each single coordinate `e` (`main.tex:443-452`). -/
theorem multilinearExt_update (f : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    multilinearExt f (Function.update x e t) =
      (1 - t) * multilinearExt f (Function.update x e 0) +
      t * multilinearExt f (Function.update x e 1) := by
  have hsum (g : Finset E → ℝ) (v : ℝ) :
      ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, Function.update x e v e') *
          (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - Function.update x e v e')) * g R =
      ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) * g R := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRsub := Finset.mem_powerset.mp hR
    congr 2
    · refine Finset.prod_congr rfl fun e' he' ↦ ?_
      exact Function.update_of_ne (Finset.mem_erase.mp (hRsub he')).1 v x
    · refine Finset.prod_congr rfl fun e' he' ↦ ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp he').1).1
      rw [Function.update_of_ne hne v x]
  rw [multilinearExt_expand_coord f (Function.update x e t) e,
    multilinearExt_expand_coord f (Function.update x e 0) e,
    multilinearExt_expand_coord f (Function.update x e 1) e]
  simp only [Function.update_self, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, hsum]

/-- Partial derivative `∇_e F(x) = ∂F(x)/∂x_e` of a function `F : (E → ℝ) → ℝ` at `x` along
coordinate `e` (`main.tex:232`). -/
noncomputable def partialDeriv (F : (E → ℝ) → ℝ) (x : E → ℝ) (e : E) : ℝ :=
  deriv (fun t : ℝ ↦ F (Function.update x e t)) (x e)

omit [Fintype E] [DecidableEq E] in
private theorem differentiable_finset_prod {ι : Type*} [Finite E]
    (s : Finset ι) (g : ι → (E → ℝ) → ℝ) (hg : ∀ i ∈ s, Differentiable ℝ (g i)) :
    Differentiable ℝ (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, g i x) = fun x ↦ g a x * ∏ i ∈ s, g i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [hprod]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

omit [Fintype E] [DecidableEq E] in
private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ → ℝ) (g' : ι → ℝ) {t : ℝ}
    (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, g i x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j t) * g' i) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hprod : (fun x ↦ ∏ i ∈ insert a s, g i x) = fun x ↦ g a x * ∏ i ∈ s, g i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [hprod]
    have hmul := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum : ∑ i ∈ s, (∏ j ∈ (insert a s).erase i, g j t) * g' i =
        g a t * ∑ i ∈ s, (∏ j ∈ s.erase i, g j t) * g' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring
    rw [hsum]
    ring

/-- The multilinear extension is everywhere differentiable on `E → ℝ`. -/
theorem differentiable_multilinearExt (f : Finset E → ℝ) :
    Differentiable ℝ (multilinearExt f) := by
  have heq : multilinearExt f =
      fun x ↦ ∑ S : Finset E, ((∏ e ∈ S, x e) * ∏ e ∈ Sᶜ, (1 - x e)) * f S := by
    ext x
    exact multilinearExt_eq_sum f x
  rw [heq]
  refine Differentiable.fun_sum fun S _ ↦ ?_
  refine Differentiable.mul_const ?_ (f S)
  refine Differentiable.mul ?_ ?_
  · exact differentiable_finset_prod S (fun e x ↦ x e) fun e _ ↦ differentiable_apply e
  · exact differentiable_finset_prod Sᶜ (fun e x ↦ 1 - x e) fun e _ ↦
      (differentiable_const 1).sub (differentiable_apply e)

/-- Exact calculus derivative of `t ↦ F(x_{-e}, t)` for the multilinear extension `F`
(`main.tex:443-452`). -/
theorem hasDerivAt_multilinearExt_update (f : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multilinearExt f (Function.update x e s))
      (multilinearExt f (Function.update x e 1) - multilinearExt f (Function.update x e 0)) t := by
  have heq : (fun s : ℝ ↦ multilinearExt f (Function.update x e s)) =
      fun s ↦ (1 - s) * multilinearExt f (Function.update x e 0) +
        s * multilinearExt f (Function.update x e 1) := by
    ext s
    exact multilinearExt_update f x e s
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * multilinearExt f (Function.update x e 0))
      ((0 - 1) * multilinearExt f (Function.update x e 0)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ s * multilinearExt f (Function.update x e 1))
      (1 * multilinearExt f (Function.update x e 1)) t :=
    (hasDerivAt_id t).mul_const _
  have h12 := h1.add h2
  convert h12 using 1
  ring

/-- Partial derivative formula `∇_e F(x) = F(x_{-e}, 1) - F(x_{-e}, 0)` (`main.tex:444-445`). -/
theorem partialDeriv_multilinearExt (f : Finset E → ℝ) (x : E → ℝ) (e : E) :
    partialDeriv (multilinearExt f) x e =
      multilinearExt f (Function.update x e 1) - multilinearExt f (Function.update x e 0) :=
  (hasDerivAt_multilinearExt_update f x e (x e)).deriv

/-- Partial derivative `∇_e F(x)` does not depend on coordinate `x_e` (`main.tex:451-452`). -/
theorem partialDeriv_multilinearExt_update (f : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    partialDeriv (multilinearExt f) (Function.update x e t) e =
      partialDeriv (multilinearExt f) x e := by
  simp only [partialDeriv_multilinearExt, Function.update_idem]

/-- Expected marginal gain formula for `∇_e F(x)` over subsets of `E \ {e}`
(`main.tex:446`). -/
theorem partialDeriv_multilinearExt_eq_sum (f : Finset E → ℝ) (x : E → ℝ) (e : E) :
    partialDeriv (multilinearExt f) x e =
      ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) *
          (f (insert e R) - f R) := by
  rw [partialDeriv_multilinearExt,
    multilinearExt_expand_coord f (Function.update x e 1) e,
    multilinearExt_expand_coord f (Function.update x e 0) e]
  simp only [Function.update_self, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
  have hsum (g : Finset E → ℝ) (v : ℝ) :
      ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, Function.update x e v e') *
          (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - Function.update x e v e')) * g R =
      ∑ R ∈ (Finset.univ.erase e).powerset,
        (∏ e' ∈ R, x e') * (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - x e')) * g R := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRsub := Finset.mem_powerset.mp hR
    congr 2
    · refine Finset.prod_congr rfl fun e' he' ↦ ?_
      exact Function.update_of_ne (Finset.mem_erase.mp (hRsub he')).1 v x
    · refine Finset.prod_congr rfl fun e' he' ↦ ?_
      have hne : e' ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp he').1).1
      rw [Function.update_of_ne hne v x]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun R _ ↦ by ring

/-- Chain rule along a differentiable curve `γ : E → ℝ → ℝ` for the multilinear extension `F`. -/
theorem hasDerivAt_multilinearExt_comp (f : Finset E → ℝ) (γ : E → ℝ → ℝ) (γ' : E → ℝ) {t : ℝ}
    (hγ : ∀ e, HasDerivAt (γ e) (γ' e) t) :
    HasDerivAt (fun s ↦ multilinearExt f (fun e ↦ γ e s))
      (∑ e : E, γ' e * partialDeriv (multilinearExt f) (fun e' ↦ γ e' t) e) t := by
  have heq : (fun s ↦ multilinearExt f (fun e ↦ γ e s)) =
      fun s ↦ ∑ S : Finset E, (∏ e : E, if e ∈ S then γ e s else 1 - γ e s) * f S := by
    ext s
    rw [multilinearExt_eq_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [prodDist_eq_prod_ite]
  rw [heq]
  have hterm (S : Finset E) :
      HasDerivAt (fun s ↦ (∏ e : E, if e ∈ S then γ e s else 1 - γ e s) * f S)
        ((∑ e : E, (∏ e' ∈ Finset.univ.erase e, if e' ∈ S then γ e' t else 1 - γ e' t) *
          (if e ∈ S then γ' e else -γ' e)) * f S) t := by
    refine HasDerivAt.mul_const ?_ (f S)
    refine hasDerivAt_finset_prod Finset.univ
      (fun e s ↦ if e ∈ S then γ e s else 1 - γ e s)
      (fun e ↦ if e ∈ S then γ' e else -γ' e) fun e _ ↦ ?_
    by_cases he : e ∈ S
    · simpa [he] using hγ e
    · have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub (hγ e)
      simpa [he] using hsub
  have hsum := HasDerivAt.fun_sum fun S (_ : S ∈ Finset.univ) ↦ hterm S
  convert hsum using 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [partialDeriv_multilinearExt_eq_sum, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset E ↦ e ∈ S)]
  have hpos :
      ∑ S : Finset E with e ∈ S,
        (∏ e' ∈ Finset.univ.erase e, if e' ∈ S then γ e' t else 1 - γ e' t) *
          (if e ∈ S then γ' e else -γ' e) * f S =
      ∑ R ∈ (Finset.univ.erase e).powerset,
        γ' e * ((∏ e' ∈ R, γ e' t) *
          (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - γ e' t)) * f (insert e R)) := by
    refine Finset.sum_bij (fun S _ ↦ S.erase e) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro e' he'
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1, Finset.mem_univ e'⟩
    · intro S₁ hS₁ S₂ hS₂ heq'
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq']
    · intro R hR
      have heR : e ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hR h)).1 rfl
      exact ⟨insert e R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self e R⟩,
        Finset.erase_insert heR⟩
    · intro S hS
      have heS : e ∈ S := (Finset.mem_filter.mp hS).2
      simp only [heS, ↓reduceIte]
      rw [Finset.insert_erase heS]
      have hsplit : ∏ e' ∈ Finset.univ.erase e, (if e' ∈ S then γ e' t else 1 - γ e' t) =
          (∏ e' ∈ S.erase e, γ e' t) *
            ∏ e' ∈ (Finset.univ.erase e) \ (S.erase e), (1 - γ e' t) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase e) (· ∈ S)]
        congr 1
        · refine Finset.prod_congr ?_ fun e' he' ↦ by
            simp [(Finset.mem_erase.mp he').2]
          ext e'; simp [Finset.mem_erase, and_comm]
        · refine Finset.prod_congr ?_ fun e' he' ↦ ?_
          · ext e'
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_sdiff]
            tauto
          · have hnot : e' ∉ S := fun hm ↦
              (Finset.mem_sdiff.mp he').2 (Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp he').1).1, hm⟩)
            simp [hnot]
      rw [hsplit]; ring
  have hneg :
      ∑ S : Finset E with e ∉ S,
        (∏ e' ∈ Finset.univ.erase e, if e' ∈ S then γ e' t else 1 - γ e' t) *
          (if e ∈ S then γ' e else -γ' e) * f S =
      ∑ R ∈ (Finset.univ.erase e).powerset,
        -(γ' e * ((∏ e' ∈ R, γ e' t) *
          (∏ e' ∈ (Finset.univ.erase e) \ R, (1 - γ e' t)) * f R)) := by
    refine Finset.sum_bij (fun S _ ↦ S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      intro e' he'
      have hne : e' ≠ e := fun h ↦ (Finset.mem_filter.mp hS).2 (h ▸ he')
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e'⟩
    · intro _ _ _ _ h; exact h
    · intro R hR
      have heR : e ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hR h)).1 rfl
      exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, heR⟩, rfl⟩
    · intro S hS
      have heS : e ∉ S := (Finset.mem_filter.mp hS).2
      simp only [heS, ↓reduceIte]
      have hsplit : ∏ e' ∈ Finset.univ.erase e, (if e' ∈ S then γ e' t else 1 - γ e' t) =
          (∏ e' ∈ S, γ e' t) * ∏ e' ∈ (Finset.univ.erase e) \ S, (1 - γ e' t) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase e) (· ∈ S)]
        congr 1
        · refine Finset.prod_congr ?_ fun e' he' ↦ by simp [he']
          ext e'
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq' ↦ heS (heq' ▸ h), h⟩⟩
        · refine Finset.prod_congr ?_ fun e' he' ↦ by
            simp [(Finset.mem_sdiff.mp he').2]
          ext e'; simp [Finset.mem_sdiff, Finset.mem_erase]
      rw [hsplit]; ring
  rw [hpos, hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ ↦ by ring

/-- Product-distribution identity `(1 - x_e) ∇_e F(x) = ∑_R prodDist x R * (f (insert e R) - f R)`.
-/
theorem one_sub_mul_partialDeriv_multilinearExt (f : Finset E → ℝ) (x : E → ℝ) (e : E) :
    (1 - x e) * partialDeriv (multilinearExt f) x e =
      ∑ R : Finset E, prodDist x R * (f (insert e R) - f R) := by
  rw [partialDeriv_multilinearExt_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun R : Finset E ↦ e ∈ R)]
  have hzero : ∑ R : Finset E with e ∈ R, prodDist x R * (f (insert e R) - f R) = 0 := by
    refine Finset.sum_eq_zero fun R hR ↦ ?_
    rw [Finset.insert_eq_of_mem (Finset.mem_filter.mp hR).2, sub_self, mul_zero]
  rw [hzero, zero_add, sum_prodDist_not_mem_eq]

/-- Non-negativity of partial derivatives of the multilinear extension for monotone `f`. -/
theorem partialDeriv_multilinearExt_nonneg {f : Finset E → ℝ} (hf : Monotone f)
    {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (e : E) :
    0 ≤ partialDeriv (multilinearExt f) x e := by
  rw [partialDeriv_multilinearExt_eq_sum]
  refine Finset.sum_nonneg fun R _ ↦ mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact Finset.prod_nonneg fun e' _ ↦ (hx e').1
  · exact Finset.prod_nonneg fun e' _ ↦ by linarith [(hx e').2]
  · exact sub_nonneg.mpr (hf (Finset.subset_insert e R))

/-- Difference along a single coordinate update equals `(t - x_e) * ∇_e F(x)`. -/
theorem multilinearExt_update_sub (f : Finset E → ℝ) (x : E → ℝ) (e : E) (t : ℝ) :
    multilinearExt f (Function.update x e t) - multilinearExt f x =
      (t - x e) * partialDeriv (multilinearExt f) x e := by
  have hx : multilinearExt f x = multilinearExt f (Function.update x e (x e)) := by
    simp
  rw [hx, multilinearExt_update f x e t, multilinearExt_update f x e (x e),
    partialDeriv_multilinearExt]
  ring

/-- Monotonicity of `f` implies coordinatewise monotonicity of its multilinear extension `F` on
`[0, 1]^E` (`main.tex:183`). -/
theorem multilinearExt_monotone {f : Finset E → ℝ} (hf : Monotone f)
    {x y : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1)
    (hxy : ∀ e, x e ≤ y e) :
    multilinearExt f x ≤ multilinearExt f y := by
  suffices ∀ (S : Finset E),
      multilinearExt f x ≤ multilinearExt f (fun e ↦ if e ∈ S then y e else x e) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S heS ih =>
    refine ih.trans ?_
    let z : E → ℝ := fun e' ↦ if e' ∈ S then y e' else x e'
    have hz_icc : ∀ e', z e' ∈ Set.Icc (0 : ℝ) 1 := by
      intro e'
      by_cases h : e' ∈ S <;> simp [z, h, hx, hy]
    have hupd : (fun e' ↦ if e' ∈ insert e S then y e' else x e') = Function.update z e (y e) := by
      ext e'
      by_cases h : e' = e
      · subst h; simp
      · simp [z, h]
    rw [hupd, ← sub_nonneg, multilinearExt_update_sub]
    have hze : z e = x e := by simp [z, heS]
    rw [hze]
    exact mul_nonneg (sub_nonneg.mpr (hxy e)) (partialDeriv_multilinearExt_nonneg hf hz_icc e)

end MultilinearExtension

section LocalSmoothnessAndLP

/-- **Definition 1** (`def:max-local-smooth`, `main.tex:224-233`): a differentiable function
`F : (E → ℝ) → ℝ` (non-negative on `[0, 1]^E`) is `(λ, μ)`-locally-smooth for `λ, μ ≥ 0` if
`∑ e ∈ S, ∇_e F(x) ≥ λ * F(1_S) - μ * F(x)` for every `S ⊆ E` and `x ∈ [0, 1]^E`. -/
structure IsLocallySmooth {E : Type*} [Fintype E] [DecidableEq E]
    (F : (E → ℝ) → ℝ) (lam mu : ℝ) : Prop where
  /-- Non-negativity of the parameter `λ`. -/
  lam_nonneg : 0 ≤ lam
  /-- Non-negativity of the parameter `μ`. -/
  mu_nonneg : 0 ≤ mu
  /-- Differentiability of `F` on `E → ℝ`. -/
  differentiable : Differentiable ℝ F
  /-- Non-negativity of `F` on `[0, 1]^E`. -/
  nonneg : ∀ x : E → ℝ, (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ F x
  /-- Local smoothness inequality `λ F(1_S) - μ F(x) ≤ ∑ e ∈ S, ∇_e F(x)`. -/
  smooth_ineq : ∀ (S : Finset E) (x : E → ℝ), (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) →
    lam * F (indicatorVec S) - mu * F x ≤ ∑ e ∈ S, partialDeriv F x e

/-- Fractional packing feasibility: `x ∈ [0, 1]^E` and `∑ e, b i e * x e ≤ 1` for every
resource `i` (`main.tex:170-174`). -/
structure IsPackingFeasible {I E : Type*} [Fintype E] (b : I → E → ℝ) (x : E → ℝ) : Prop where
  /-- Box constraints `0 ≤ x_e ≤ 1`. -/
  mem_Icc : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1
  /-- Resource capacity constraints `∑_e b_{i,e} x_e ≤ 1`. -/
  capacity : ∀ i, ∑ e, b i e * x e ≤ 1

/-- Configuration LP primal objective `∑ S, f(1_S) * z_S` (`main.tex:386`). -/
def configPrimalObj {E : Type*} [Fintype E] (f : Finset E → ℝ) (z : Finset E → ℝ) : ℝ :=
  ∑ S : Finset E, f S * z S

/-- Configuration LP primal feasibility (`main.tex:387-390`). -/
structure IsConfigPrimalFeasible {I E : Type*} [Fintype E] [DecidableEq E]
    (b : I → E → ℝ) (x : E → ℝ) (z : Finset E → ℝ) : Prop where
  /-- Non-negativity of primal variables `x_e ≥ 0`. -/
  x_nonneg : ∀ e, 0 ≤ x e
  /-- Non-negativity of configuration probabilities `z_S ≥ 0`. -/
  z_nonneg : ∀ S, 0 ≤ z S
  /-- Packing constraints `∑_e b_{i,e} x_e ≤ 1`. -/
  capacity : ∀ i, ∑ e, b i e * x e ≤ 1
  /-- Marginal consistency `∑_{S ∋ e} z_S = x_e`. -/
  marginal : ∀ e, ∑ S : Finset E with e ∈ S, z S = x e
  /-- Normalization `∑_S z_S = 1`. -/
  sum_z : ∑ S : Finset E, z S = 1

/-- Configuration LP dual objective `∑ i, α_i + γ` (`main.tex:396`). -/
def configDualObj {I : Type*} [Fintype I] (α : I → ℝ) (γ : ℝ) : ℝ :=
  (∑ i, α i) + γ

/-- Configuration LP dual feasibility (`main.tex:397-399`). -/
structure IsConfigDualFeasible {I E : Type*} [Fintype I]
    (b : I → E → ℝ) (f : Finset E → ℝ) (α : I → ℝ) (β : E → ℝ) (γ : ℝ) : Prop where
  /-- Non-negativity of dual variables `α_i ≥ 0`. -/
  alpha_nonneg : ∀ i, 0 ≤ α i
  /-- First dual constraint `∑_i b_{i,e} α_i ≥ β_e`. -/
  dual_elem : ∀ e, β e ≤ ∑ i, b i e * α i
  /-- Second dual constraint `γ + ∑_{e ∈ S} β_e ≥ f(1_S)`. -/
  dual_config : ∀ S : Finset E, f S ≤ γ + ∑ e ∈ S, β e

/-- Weak duality for the configuration LP (`main.tex:206, 384-401`). -/
theorem config_weak_duality {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    {b : I → E → ℝ} {f : Finset E → ℝ}
    {x : E → ℝ} {z : Finset E → ℝ} {α : I → ℝ} {β : E → ℝ} {γ : ℝ}
    (hp : IsConfigPrimalFeasible b x z) (hd : IsConfigDualFeasible b f α β γ) :
    configPrimalObj f z ≤ configDualObj α γ := by
  classical
  obtain ⟨hx0, hz0, hpack, hmarg, htot⟩ := hp
  obtain ⟨hα0, hdual1, hdual2⟩ := hd
  have h1 : ∑ S : Finset E, f S * z S ≤ ∑ S : Finset E, (γ + ∑ e ∈ S, β e) * z S :=
    Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (hdual2 S) (hz0 S)
  have h2 : ∑ S : Finset E, (γ + ∑ e ∈ S, β e) * z S =
      γ * (∑ S : Finset E, z S) + ∑ e : E, β e * ∑ S : Finset E with e ∈ S, z S := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    calc ∑ S : Finset E, ∑ e ∈ S, β e * z S
        = ∑ S : Finset E, ∑ e : E, if e ∈ S then β e * z S else 0 := by
            refine Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.sum_filter]; simp
      _ = ∑ e : E, ∑ S : Finset E, if e ∈ S then β e * z S else 0 := Finset.sum_comm
      _ = ∑ e : E, β e * ∑ S : Finset E with e ∈ S, z S := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
  have h3 : ∑ e : E, β e * x e ≤ ∑ e : E, (∑ i, b i e * α i) * x e :=
    Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hdual1 e) (hx0 e)
  have h4 : ∑ e : E, (∑ i, b i e * α i) * x e = ∑ i : I, α i * ∑ e : E, b i e * x e := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have h5 : ∑ i : I, α i * ∑ e : E, b i e * x e ≤ ∑ i : I, α i := by
    calc ∑ i : I, α i * ∑ e : E, b i e * x e
        ≤ ∑ i : I, α i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpack i) (hα0 i)
      _ = ∑ i : I, α i := by simp
  rw [configPrimalObj, configDualObj]
  calc ∑ S : Finset E, f S * z S
      ≤ γ * (∑ S : Finset E, z S) + ∑ e : E, β e * ∑ S : Finset E with e ∈ S, z S := by
        rw [← h2]; exact h1
    _ = γ + ∑ e : E, β e * x e := by simp [htot, hmarg]
    _ ≤ γ + ∑ i : I, α i := add_le_add_right (h3.trans (h4.le.trans h5)) γ
    _ = (∑ i : I, α i) + γ := add_comm _ _

/-- Sound half of Lemma 2 (`main.tex:677-684`): any packing-feasible `x` paired with `prodDist x`
is feasible for the configuration LP and has objective value `multilinearExt f x`. -/
theorem isConfigPrimalFeasible_prodDist {I E : Type*} [Fintype E] [DecidableEq E]
    {b : I → E → ℝ} {x : E → ℝ} (hx : IsPackingFeasible b x) :
    IsConfigPrimalFeasible b x (prodDist x) :=
  ⟨fun e ↦ (hx.mem_Icc e).1, prodDist_nonneg hx.mem_Icc, hx.capacity,
    sum_prodDist_mem_eq x, sum_prodDist_eq_one x⟩

theorem configPrimalObj_prodDist {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (x : E → ℝ) :
    configPrimalObj f (prodDist x) = multilinearExt f x := by
  rw [configPrimalObj, multilinearExt_eq_sum]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

/-- Positive support of constraint row `i`. -/
noncomputable def rowSupport {I E : Type*} [Fintype E] (b : I → E → ℝ) (i : I) : Finset E :=
  let _ := Classical.decPred (fun e : E ↦ 0 < b i e)
  Finset.univ.filter (fun e ↦ 0 < b i e)

theorem mem_rowSupport_iff {I E : Type*} [Fintype E] {b : I → E → ℝ} {i : I} {e : E} :
    e ∈ rowSupport b i ↔ 0 < b i e := by
  classical
  simp [rowSupport]

/-- Row sparsity `d = max_i |{e : b_{i,e} > 0}|` (`main.tex:255, 408`). -/
noncomputable def rowSparsity {I E : Type*} [Fintype I] [Fintype E] (b : I → E → ℝ) : ℕ :=
  Finset.univ.sup (fun i ↦ (rowSupport b i).card)

theorem rowSparsity_eq_of_forall_card {I E : Type*} [Fintype I] [Fintype E] [Nonempty I]
    {b : I → E → ℝ} {k : ℕ} (hk : ∀ i, (rowSupport b i).card = k) :
    rowSparsity b = k := by
  unfold rowSparsity
  refine le_antisymm (Finset.sup_le fun i _ ↦ (hk i).le) ?_
  obtain ⟨i⟩ := ‹Nonempty I›
  calc k = (rowSupport b i).card := (hk i).symm
    _ ≤ Finset.univ.sup (fun j ↦ (rowSupport b j).card) :=
        Finset.le_sup (f := fun j ↦ (rowSupport b j).card) (Finset.mem_univ i)

/-- Maximum divergence `ρ = max_i max_{e, e' : b_{i,e'} > 0} b_{i,e} / b_{i,e'}`
(`main.tex:256, 409`). -/
noncomputable def rowDivergence {I E : Type*} [Fintype I] [Fintype E] (b : I → E → ℝ) : ℝ :=
  let _ := Classical.decPred (fun p : I × E × E ↦ 0 < b p.1 p.2.2)
  let s := Finset.univ.filter (fun p : I × E × E ↦ 0 < b p.1 p.2.2)
  if h : s.Nonempty then s.sup' h (fun p ↦ b p.1 p.2.1 / b p.1 p.2.2) else 0

theorem rowDivergence_eq_of_bounds {I E : Type*} [Fintype I] [Fintype E]
    {b : I → E → ℝ} {r : ℝ}
    (hle : ∀ i e e', 0 < b i e' → b i e / b i e' ≤ r)
    (hatt : ∃ i e e', 0 < b i e' ∧ b i e / b i e' = r) :
    rowDivergence b = r := by
  classical
  unfold rowDivergence
  obtain ⟨i₀, e₀, e₀', hpos, heq⟩ := hatt
  have hmem : (i₀, e₀, e₀') ∈ Finset.univ.filter (fun p : I × E × E ↦ 0 < b p.1 p.2.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
  have hne : (Finset.univ.filter (fun p : I × E × E ↦ 0 < b p.1 p.2.2)).Nonempty := ⟨_, hmem⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun p hp ↦ hle p.1 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2
  · calc r = b i₀ e₀ / b i₀ e₀' := heq.symm
      _ ≤ _ := Finset.le_sup' (f := fun p : I × E × E ↦ b p.1 p.2.1 / b p.1 p.2.2) hmem

theorem rowDivergence_eq_one_of_const_pos {I E : Type*} [Fintype I] [Fintype E]
    [Nonempty I] [Nonempty E] {c : ℝ} (hc : 0 < c) :
    rowDivergence (fun (_ : I) (_ : E) ↦ c) = 1 := by
  classical
  unfold rowDivergence
  have hne : (Finset.univ.filter (fun _ : I × E × E ↦ 0 < c)).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨e⟩ := ‹Nonempty E›
    exact ⟨(i, e, e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun p _ ↦ ?_
    simp [div_self hc.ne']
  · obtain ⟨p, hp⟩ := hne
    calc (1 : ℝ) = c / c := (div_self hc.ne').symm
      _ ≤ _ := Finset.le_sup' (f := fun _ : I × E × E ↦ c / c) hp

theorem rowSparsity_const_pos {I E : Type*} [Fintype I] [Fintype E] [Nonempty I]
    {c : ℝ} (hc : 0 < c) :
    rowSparsity (fun (_ : I) (_ : E) ↦ c) = Fintype.card E := by
  classical
  unfold rowSparsity rowSupport
  have hcard (i : I) : (Finset.univ.filter (fun _ : E ↦ 0 < c)).card = Fintype.card E := by
    simp [hc]
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun i _ ↦ (hcard i).le
  · obtain ⟨i⟩ := ‹Nonempty I›
    calc Fintype.card E = (Finset.univ.filter (fun _ : E ↦ 0 < c)).card := (hcard i).symm
      _ ≤ Finset.univ.sup (fun _ : I ↦ (Finset.univ.filter (fun _ : E ↦ 0 < c)).card) :=
          Finset.le_sup (f := fun _ : I ↦ (Finset.univ.filter (fun _ : E ↦ 0 < c)).card)
            (Finset.mem_univ i)

/-- Scaling factor `r(η) = inf_{0 ≤ u ≤ 1, F(u) > 0} F(u / (1 + η)) / F(u)` (`main.tex:261`). -/
noncomputable def scalingRatio {E : Type*} (F : (E → ℝ) → ℝ) (η : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : E → ℝ, (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < F u ∧
    r = F (fun e ↦ u e / (1 + η)) / F u }

theorem le_scalingRatio {E : Type*} {F : (E → ℝ) → ℝ} {η c : ℝ}
    (hne : ∃ u : E → ℝ, (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < F u)
    (hbound : ∀ u : E → ℝ, (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) → 0 < F u →
      c ≤ F (fun e ↦ u e / (1 + η)) / F u) :
    c ≤ scalingRatio F η := by
  refine le_csInf ?_ ?_
  · obtain ⟨u, hu, hpos⟩ := hne
    exact ⟨F (fun e ↦ u e / (1 + η)) / F u, u, hu, hpos, rfl⟩
  · rintro r ⟨u, hu, hpos, rfl⟩
    exact hbound u hu hpos

theorem scalingRatio_le {E : Type*} {F : (E → ℝ) → ℝ} {η : ℝ}
    (hnonneg : ∀ u : E → ℝ, (∀ e, u e ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ F u)
    (hη : 0 < η) {u : E → ℝ} (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < F u) :
    scalingRatio F η ≤ F (fun e ↦ u e / (1 + η)) / F u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, hpos, rfl⟩
  rintro r ⟨v, hv, hvpos, rfl⟩
  refine div_nonneg (hnonneg _ fun e ↦ ?_) hvpos.le
  constructor
  · exact div_nonneg (hv e).1 (by linarith)
  · rw [div_le_one (by linarith)]
    linarith [(hv e).2]

end LocalSmoothnessAndLP

section OnlineModel

/-- An online fractional packing instance with resource type `I` and `n` arriving elements
(`main.tex:170-189`). -/
structure PackingInstance (I : Type*) (n : ℕ) where
  /-- Resource requirement matrix `b_{i,e} ≥ 0`. -/
  b : I → Fin n → ℝ
  /-- Non-negativity of resource requirements. -/
  b_nonneg : ∀ i e, 0 ≤ b i e
  /-- Non-negative monotone objective set function `f : 2^E → ℝ⁺`. -/
  f : Finset (Fin n) → ℝ
  /-- Non-negativity of `f`. -/
  f_nonneg : ∀ S, 0 ≤ f S
  /-- Monotonicity of `f`. -/
  f_mono : Monotone f
  /-- Binary prediction vector `x^pred ∈ {0, 1}^n`. -/
  xPred : Fin n → Bool

/-- Two packing instances on the same resource set agree on the first `k + 1` arrivals
(resource requirements, predictions, and objective oracle values on subsets of `{0, ..., k}`). -/
structure AgreeOnPrefix {I : Type*} {n : ℕ} (inst₁ inst₂ : PackingInstance I n) (k : ℕ) : Prop where
  /-- Agreement of resource requirements up to arrival `k`. -/
  b_eq : ∀ i (e : Fin n), e.1 ≤ k → inst₁.b i e = inst₂.b i e
  /-- Agreement of predictions up to arrival `k`. -/
  xPred_eq : ∀ (e : Fin n), e.1 ≤ k → inst₁.xPred e = inst₂.xPred e
  /-- Agreement of objective values on subsets of arrived elements `{0, ..., k}`. -/
  f_eq : ∀ S : Finset (Fin n), (∀ e ∈ S, e.1 ≤ k) → inst₁.f S = inst₂.f S

/-- Prediction vector as a `{0, 1}`-valued real vector. -/
def PackingInstance.predVec {I : Type*} {n : ℕ} (inst : PackingInstance I n) : Fin n → ℝ :=
  fun e ↦ if inst.xPred e then 1 else 0

@[simp]
theorem PackingInstance.predVec_of_true {I : Type*} {n : ℕ} {inst : PackingInstance I n}
    {e : Fin n} (h : inst.xPred e = true) :
    inst.predVec e = 1 := by
  simp [PackingInstance.predVec, h]

@[simp]
theorem PackingInstance.predVec_of_false {I : Type*} {n : ℕ} {inst : PackingInstance I n}
    {e : Fin n} (h : inst.xPred e = false) :
    inst.predVec e = 0 := by
  simp [PackingInstance.predVec, h]

theorem PackingInstance.predVec_mem_Icc {I : Type*} {n : ℕ} (inst : PackingInstance I n)
    (e : Fin n) : inst.predVec e ∈ Set.Icc (0 : ℝ) 1 := by
  cases h : inst.xPred e <;> simp [PackingInstance.predVec, h]

theorem PackingInstance.isPackingFeasible_predVec_of_false {I : Type*} {n : ℕ}
    {inst : PackingInstance I n} (h : ∀ e, inst.xPred e = false) :
    IsPackingFeasible inst.b inst.predVec :=
  ⟨inst.predVec_mem_Icc, fun _ ↦ by simp [PackingInstance.predVec_of_false (h _)]⟩

/-- Objective value `P(I)` of the prediction (zero if infeasible; `main.tex:188`). -/
noncomputable def PackingInstance.predObj {I : Type*} {n : ℕ}
    (inst : PackingInstance I n) : ℝ :=
  let _ := Classical.dec (IsPackingFeasible inst.b inst.predVec)
  if IsPackingFeasible inst.b inst.predVec then multilinearExt inst.f inst.predVec else 0

/-- A causal online fractional packing algorithm: upon receiving each element `k`, its irrevocable
decision `x_k` depends only on the information revealed up to arrival `k`, and the resulting
vector is always packing-feasible (`main.tex:185-196`). -/
structure OnlinePackingAlg where
  /-- Fractional allocation produced by the algorithm on an instance. -/
  run : ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}, PackingInstance I n → (Fin n → ℝ)
  /-- Every output allocation is packing-feasible. -/
  feasible : ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (inst : PackingInstance I n),
    IsPackingFeasible inst.b (run inst)
  /-- Causality: decision at arrival `k` depends only on the prefix `0, ..., k`. -/
  causal : ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (inst₁ inst₂ : PackingInstance I n) (k : Fin n),
    AgreeOnPrefix inst₁ inst₂ k.1 → run inst₁ k = run inst₂ k

end OnlineModel

end Papers.arxiv_2110_00391
