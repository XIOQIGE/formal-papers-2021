module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, Michael E. Zieve, "Shared
   values of meromorphic functions on a compact Riemann surface", arXiv:2103.07917 (v1),
   https://arxiv.org/abs/2103.07917, DOI: https://doi.org/10.1080/17476933.2021.1882439.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order

import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-!
# Pole-Sum Formula and Difference Degree Bound for Meromorphic Functions

This module proves that the analytic degree of a meromorphic function `f` on a compact connected
Riemann surface `X` equals the sum of its pole orders across `X`, and deduces the
difference-degree bound: for any two meromorphic functions `p` and `q` on `X`,

`degree ⇑(p - q) ≤ degree ⇑p + degree ⇑q`.

## Main declarations

- `Papers.arxiv_2103_07917.poleOrder`: the pole order of `f` at `x : X` in `ℕ`
  (`0` away from poles or when `f = 0`).
- `Papers.arxiv_2103_07917.degree_eq_finsum_poleOrder`:
  `degree ⇑f = ∑ᶠ x, poleOrder f x`.
- `Papers.arxiv_2103_07917.degree_sub_le`:
  `degree ⇑(p - q) ≤ degree ⇑p + degree ⇑q`.

## Source correspondence

- `main.tex` (`arXiv:2103.07917v1`, Lemma 2.1, lines 137–146):
  `Papers.arxiv_2103_07917.degree_sub_le`.
-/

public section

noncomputable section

open Filter Function OnePoint Set Topology
open TauCeti.AlgebraicGeometry
open scoped Manifold

namespace Papers.arxiv_2103_07917

open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

section PoleOrderAndDifference

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X]

/-- The **pole order** of a meromorphic function `f` at `x : X` as a natural number: `-ord_x(f)`
when `x` is a pole of `f`, and `0` when `f` is finite at `x` or `f = 0`. -/
def poleOrder (f : MeromorphicFunction X) (x : X) : ℕ :=
  let _ := Classical.propDecidable (f = 0)
  if h : f = 0 then 0 else
    Int.toNat (max 0 (-(order x f).untop ((order x).ne_top_iff.2 h)))

/-- Definition lemma for `Papers.arxiv_2103_07917.poleOrder`. -/
theorem poleOrder_def (f : MeromorphicFunction X) (x : X) :
    poleOrder f x =
      let _ := Classical.propDecidable (f = 0)
      if h : f = 0 then 0 else
        Int.toNat (max 0 (-(order x f).untop ((order x).ne_top_iff.2 h))) := by
  rfl

/-- At a non-pole point, `poleOrder f x = 0`. -/
@[simp, grind =]
theorem poleOrder_eq_zero_of_ne_infty {f : MeromorphicFunction X} {x : X}
    (hx : f x ≠ (∞ : OnePoint ℂ)) :
    poleOrder f x = 0 := by
  classical
  rw [poleOrder_def]
  split_ifs with h
  · rfl
  · have hnn : 0 ≤ order x f := order_nonneg_iff.2 hx
    have hcoe : ((order x f).untop ((order x).ne_top_iff.2 h) : WithTop ℤ) = order x f :=
      WithTop.coe_untop _ _
    rw [← hcoe, WithTop.coe_nonneg] at hnn
    have hmax : max 0 (-(order x f).untop ((order x).ne_top_iff.2 h)) = 0 := by omega
    rw [hmax]
    rfl

/-- `poleOrder f x` vanishes identically for `f = 0`. -/
theorem poleOrder_zero (x : X) : poleOrder (0 : MeromorphicFunction X) x = 0 :=
  poleOrder_eq_zero_of_ne_infty (by simp)

/-- At a pole of `f`, `poleOrder f x` is strictly positive. -/
theorem poleOrder_pos_of_eq_infty {f : MeromorphicFunction X} {x : X}
    (hx : f x = (∞ : OnePoint ℂ)) :
    0 < poleOrder f x := by
  classical
  have hf : f ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun g : MeromorphicFunction X ↦ g x) h
    rw [coe_zero, hx] at h0
    exact OnePoint.infty_ne_coe 0 h0
  rw [poleOrder_def, dite_eq_right (fun h ↦ absurd h hf)]
  have hlt : order x f < 0 := order_neg_iff.2 hx
  have hcoe : ((order x f).untop ((order x).ne_top_iff.2 hf) : WithTop ℤ) = order x f :=
    WithTop.coe_untop _ _
  rw [← hcoe, WithTop.coe_lt_zero] at hlt
  omega

/-- At a pole of a nonzero meromorphic function `f`, `(poleOrder f x : ℤ) = -(order x f).untop`. -/
theorem coe_poleOrder_of_eq_infty {f : MeromorphicFunction X} (hf : f ≠ 0) {x : X}
    (hx : f x = (∞ : OnePoint ℂ)) :
    (poleOrder f x : ℤ) = -(order x f).untop ((order x).ne_top_iff.2 hf) := by
  classical
  rw [poleOrder_def, dite_eq_right (fun h ↦ absurd h hf)]
  have hlt : order x f < 0 := order_neg_iff.2 hx
  have hcoe : ((order x f).untop ((order x).ne_top_iff.2 hf) : WithTop ℤ) = order x f :=
    WithTop.coe_untop _ _
  rw [← hcoe, WithTop.coe_lt_zero] at hlt
  omega

/-- Pointwise subadditivity of pole orders under subtraction: every pole of `p - q` of order `k`
is a pole of order at least `k` in `p` or `q`. -/
theorem poleOrder_sub_le (p q : MeromorphicFunction X) (x : X) :
    poleOrder (p - q) x ≤ poleOrder p x + poleOrder q x := by
  classical
  by_cases hpq : p - q = 0
  · simp [hpq]
  by_cases hx : (p - q) x = (∞ : OnePoint ℂ)
  · by_cases hp : p = 0
    · subst hp
      rw [zero_sub] at hpq hx ⊢
      have hord : order x (-q) = order x q := (order x).map_neg q
      have hq : q ≠ 0 := fun h ↦ hpq (by simp [h])
      have hqinf : q x = (∞ : OnePoint ℂ) := by
        rw [← order_neg_iff, ← hord, order_neg_iff]
        exact hx
      have h1 : (poleOrder (-q) x : ℤ) =
          -(order x (-q)).untop ((order x).ne_top_iff.2 hpq) :=
        coe_poleOrder_of_eq_infty hpq hx
      have h2 : (poleOrder q x : ℤ) = -(order x q).untop ((order x).ne_top_iff.2 hq) :=
        coe_poleOrder_of_eq_infty hq hqinf
      have h3 : (order x (-q)).untop ((order x).ne_top_iff.2 hpq) =
          (order x q).untop ((order x).ne_top_iff.2 hq) :=
        WithTop.coe_injective <| by rw [WithTop.coe_untop, WithTop.coe_untop, hord]
      omega
    by_cases hq : q = 0
    · subst hq
      rw [sub_zero]
      omega
    have hmin : min (order x p) (order x q) ≤ order x (p - q) := by
      rw [sub_eq_add_neg, ← (order x).map_neg q]
      exact (order x).map_add p (-q)
    have hcoepq : ((order x (p - q)).untop ((order x).ne_top_iff.2 hpq) : WithTop ℤ) =
        order x (p - q) := WithTop.coe_untop _ _
    have hcoep : ((order x p).untop ((order x).ne_top_iff.2 hp) : WithTop ℤ) = order x p :=
      WithTop.coe_untop _ _
    have hcoeq : ((order x q).untop ((order x).ne_top_iff.2 hq) : WithTop ℤ) = order x q :=
      WithTop.coe_untop _ _
    have hleZ : min ((order x p).untop ((order x).ne_top_iff.2 hp))
        ((order x q).untop ((order x).ne_top_iff.2 hq)) ≤
        (order x (p - q)).untop ((order x).ne_top_iff.2 hpq) := by
      rw [← WithTop.coe_le_coe, WithTop.coe_min, hcoep, hcoeq, hcoepq]
      exact hmin
    have h1 : (poleOrder (p - q) x : ℤ) =
        -(order x (p - q)).untop ((order x).ne_top_iff.2 hpq) :=
      coe_poleOrder_of_eq_infty hpq hx
    have h2 : -(order x p).untop ((order x).ne_top_iff.2 hp) ≤ (poleOrder p x : ℤ) := by
      rw [poleOrder_def, dite_eq_right (fun h ↦ absurd h hp)]
      omega
    have h3 : -(order x q).untop ((order x).ne_top_iff.2 hq) ≤ (poleOrder q x : ℤ) := by
      rw [poleOrder_def, dite_eq_right (fun h ↦ absurd h hq)]
      omega
    omega
  · rw [poleOrder_eq_zero_of_ne_infty hx]
    exact Nat.zero_le _

/-- Constant meromorphic functions have degree `0`. -/
theorem degree_algebraMap (c : ℂ) :
    degree ⇑(algebraMap ℂ (MeromorphicFunction X) c) = 0 := by
  rw [degree_def]
  have hzero : ∀ y : OnePoint ℂ,
      fiberMultiplicitySum (⇑(algebraMap ℂ (MeromorphicFunction X) c)) y = 0 := by
    intro y
    rw [fiberMultiplicitySum_def]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    rw [coe_algebraMap]
    exact localMultiplicity_const _ x
  simp only [coe_algebraMap] at hzero
  simp [hzero]

variable [CompactSpace X] [T2Space X]

/-- **Pole-sum formula for the degree**: the analytic degree of any meromorphic function `f` on a
compact connected Riemann surface `X` equals the sum of its pole orders over `X`. -/
theorem degree_eq_finsum_poleOrder (f : MeromorphicFunction X) :
    degree ⇑f = ∑ᶠ x, poleOrder f x := by
  classical
  by_cases hnc : ∃ x y, f x ≠ f y
  · let φ : FiniteHolomorphicMap X (OnePoint ℂ) :=
      FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hnc
    have hdeg := degree_eq_fiber_sum φ (∞ : OnePoint ℂ)
    have hsupp : Function.support (poleOrder f) ⊆ f.finite_setOf_eq_infty.toFinset := by
      intro x hx
      rw [Function.mem_support] at hx
      rw [Finset.mem_coe, Finite.mem_toFinset, mem_ofPred_eq]
      by_contra hne
      exact hx (poleOrder_eq_zero_of_ne_infty hne)
    have hcoephi : (⇑φ : X → OnePoint ℂ) = ⇑f := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
    rw [← hcoephi, hdeg, finsum_eq_sum_of_support_subset _ hsupp]
    have hfin : (φ.finite_fiber (∞ : OnePoint ℂ)).toFinset = f.finite_setOf_eq_infty.toFinset := by
      ext x
      simp [φ, FiniteHolomorphicMap.coe_ofMDifferentiable]
    rw [hfin]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxinf : f x = (∞ : OnePoint ℂ) := (f.finite_setOf_eq_infty.mem_toFinset).1 hx
    have hf0 : f ≠ 0 := fun h0 ↦ by
      rw [h0, coe_zero] at hnc
      obtain ⟨a, _, hab⟩ := hnc
      exact hab rfl
    let u : (MeromorphicFunction X)ˣ := Units.mk0 f hf0
    have hcomp : Units.map (comapₐ φ φ.holomorphic φ.nonconstant).toMonoidHom
        (Units.mk0 coordinate coordinate_ne_zero) = u := by
      apply Units.ext
      apply MeromorphicFunction.ext
      intro y
      simp [φ, u, FiniteHolomorphicMap.coe_ofMDifferentiable]
    have hd := principalDivisor_comap φ (Units.mk0 coordinate coordinate_ne_zero)
    rw [hcomp, principalDivisor_coordinate, map_sub, divisorPullback_ofPoint,
      divisorPullback_ofPoint] at hd
    have hcx := congrArg (fun D ↦ WeilDivisor.coeff D x) hd
    have hfxinf : φ x = (∞ : OnePoint ℂ) := by rw [congrFun hcoephi x, hxinf]
    have hne : (∞ : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := OnePoint.infty_ne_coe 0
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofFinsetWithMultiplicity,
      Finite.mem_toFinset, mem_preimage, mem_singleton_iff, hfxinf, hne, ↓reduceIte,
      Nat.cast_zero, zero_sub] at hcx
    have hord : ((WeilDivisor.coeff ((orderSystem X).principalDivisor (Additive.ofMul u)) x : ℤ) :
        WithTop ℤ) = order x f := by
      rw [coe_coeff_principalDivisor_orderSystem]
      rfl
    have hcoe : ((order x f).untop ((order x).ne_top_iff.2 hf0) : WithTop ℤ) = order x f :=
      WithTop.coe_untop _ _
    have hcx' : ((WeilDivisor.coeff ((orderSystem X).principalDivisor (Additive.ofMul u)) x : ℤ) :
        WithTop ℤ) = ((-(localMultiplicity (⇑φ) x : ℤ) : ℤ) : WithTop ℤ) :=
      congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) hcx
    have hneg : ((order x f).untop ((order x).ne_top_iff.2 hf0) : ℤ) =
        -(localMultiplicity (⇑φ) x : ℤ) :=
      WithTop.coe_injective (hcoe.trans (hord.symm.trans hcx'))
    have hpo := coe_poleOrder_of_eq_infty hf0 hxinf
    change localMultiplicity (⇑φ) x = poleOrder f x
    omega
  · have hc : f ∈ range (algebraMap ℂ (MeromorphicFunction X)) := by
      by_contra hnot
      exact hnc (f.exists_apply_ne_of_notMem_range_algebraMap hnot)
    obtain ⟨c, rfl⟩ := hc
    have hzero (x : X) : poleOrder (algebraMap ℂ (MeromorphicFunction X) c) x = 0 :=
      poleOrder_eq_zero_of_ne_infty (by simp [coe_algebraMap, OnePoint.coe_ne_infty])
    rw [degree_algebraMap]
    simp_rw [hzero]
    simp

/-- For any two meromorphic functions `p` and `q` on a compact connected Riemann surface `X`,
`degree ⇑(p - q) ≤ degree ⇑p + degree ⇑q`. -/
theorem degree_sub_le (p q : MeromorphicFunction X) :
    degree ⇑(p - q) ≤ degree ⇑p + degree ⇑q := by
  have hfin (f : MeromorphicFunction X) : (Function.support (poleOrder f)).Finite := by
    refine f.finite_setOf_eq_infty.subset fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_ofPred_eq]
    by_contra hne
    exact hx (poleOrder_eq_zero_of_ne_infty hne)
  rw [degree_eq_finsum_poleOrder, degree_eq_finsum_poleOrder, degree_eq_finsum_poleOrder,
    ← finsum_add_distrib (hfin p) (hfin q)]
  refine finsum_le_finsum (hfin (p - q)) ((hfin p).union (hfin q) |>.subset fun x hx ↦ ?_)
    (poleOrder_sub_le p q)
  rw [Function.mem_support] at hx
  rcases em (poleOrder p x ≠ 0) with hp | hp
  · exact Or.inl hp
  · rcases em (poleOrder q x ≠ 0) with hq | hq
    · exact Or.inr hq
    · exfalso
      apply hx
      simp [not_not.1 hp, not_not.1 hq]

end PoleOrderAndDifference

end Papers.arxiv_2103_07917

end
