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

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Analysis.Complex.RiemannSurface.Ramification
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Shared Values, Möbius Normalization, and Zero-Count Bounds

This module defines the shared-value set of two meromorphic functions `p` and `q` on a compact
connected Riemann surface `X`:

`sharedValues p q = { α : OnePoint ℂ | ⇑p ⁻¹' {α} = ⇑q ⁻¹' {α} }`,

and provides the Möbius normalization and zero-counting lemmas needed for the shared-value bound:
1. For any finite subset `T ⊆ OnePoint ℂ`, there exists `μ : PSL(2, ℂ)` such that
   `(∞ : OnePoint ℂ) ∉ (fun y ↦ μ • y) '' T`.
2. Post-composing a nonconstant meromorphic function `f` by `μ : PSL(2, ℂ)` yields a meromorphic
   function `pslSmulMero μ f hnc` with the same degree (`degree ⇑(pslSmulMero μ f hnc) = degree ⇑f`)
   and preserving non-equality and shared-value subsets.
3. For any nonzero meromorphic function `h` on `X`, the number of zeros of `h` is at most
   `degree ⇑h`; consequently, when `p ≠ q`, `(∞ : OnePoint ℂ) ∉ T`, and
   `T ⊆ sharedValues p q`, we have `(⇑p ⁻¹' T).ncard ≤ degree ⇑(p - q)`.

## Main declarations

- `Papers.arxiv_2103_07917.sharedValues`: the shared-value set
  `{ α : OnePoint ℂ | ⇑p ⁻¹' {α} = ⇑q ⁻¹' {α} }`.
- `Papers.arxiv_2103_07917.pslSmulMero`: post-composition of a nonconstant
  meromorphic function by a Möbius transformation `μ : PSL(2, ℂ)`.
- `Papers.arxiv_2103_07917.exists_psl_infty_notMem_image`: avoiding `∞` for
  any finite target subset via `PSL(2, ℂ)`.
- `Papers.arxiv_2103_07917.ncard_eq_zero_le_degree`:
  `{ x | h x = ((0 : ℂ) : OnePoint ℂ) }.ncard ≤ degree ⇑h`.
- `Papers.arxiv_2103_07917.ncard_preimage_le_degree_sub`:
  `(⇑p ⁻¹' T).ncard ≤ degree ⇑(p - q)` when `p ≠ q`, `(∞ : OnePoint ℂ) ∉ T`, and
  `T ⊆ sharedValues p q`.

## Source correspondence

- `main.tex` (`arXiv:2103.07917v1`, Section 1, lines 107–108, and
  Proof of Theorem 1.2, lines 149–150, 170–175):
  `Papers.arxiv_2103_07917.sharedValues`,
  `Papers.arxiv_2103_07917.exists_psl_infty_notMem_image`,
  `Papers.arxiv_2103_07917.ncard_preimage_le_degree_sub`.
-/

public section

noncomputable section

open Filter Function OnePoint Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2103_07917

open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

section SharedValues

/-- The **shared-value set** of two meromorphic functions `p` and `q` on a Riemann surface `X`:
all points `α : OnePoint ℂ` of the Riemann sphere having identical preimages under `p` and `q`. -/
def sharedValues {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p q : MeromorphicFunction X) : Set (OnePoint ℂ) :=
  {α : OnePoint ℂ | ⇑p ⁻¹' {α} = ⇑q ⁻¹' {α}}

/-- Definition lemma for `Papers.arxiv_2103_07917.sharedValues`. -/
theorem sharedValues_def {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p q : MeromorphicFunction X) :
    sharedValues p q = {α : OnePoint ℂ | ⇑p ⁻¹' {α} = ⇑q ⁻¹' {α}} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2103_07917.sharedValues`. -/
@[simp, grind =]
theorem mem_sharedValues {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p q : MeromorphicFunction X} {α : OnePoint ℂ} :
    α ∈ sharedValues p q ↔ ⇑p ⁻¹' {α} = ⇑q ⁻¹' {α} := by
  rfl

/-- Any finite subset `T` of the Riemann sphere can be moved off `∞` by some Möbius
transformation `μ : PSL(2, ℂ)`. -/
theorem exists_psl_infty_notMem_image (T : Set (OnePoint ℂ)) (hT : T.Finite) :
    ∃ μ : PSL(2, ℂ), (∞ : OnePoint ℂ) ∉ (fun y ↦ μ • y) '' T := by
  have hinf : (Tᶜ : Set (OnePoint ℂ)).Nonempty := by
    have : Infinite (OnePoint ℂ) := inferInstance
    exact hT.infinite_compl.nonempty
  obtain ⟨y₀, hy₀⟩ := hinf
  obtain ⟨μ, hμ⟩ := MulAction.exists_smul_eq PSL(2, ℂ) y₀ (∞ : OnePoint ℂ)
  refine ⟨μ, fun ⟨y, hy, hyμ⟩ ↦ hy₀ ?_⟩
  have heq : y = y₀ := (MulAction.toPerm μ).injective (hyμ.trans hμ.symm)
  rwa [← heq]

end SharedValues

section MoebiusAction

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Post-composing a nonconstant meromorphic function `f` on `X` with a Möbius transformation
`μ : PSL(2, ℂ)` yields a meromorphic function `μ • f`. -/
def pslSmulMero (μ : PSL(2, ℂ)) (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) : MeromorphicFunction X :=
  have hsmul : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun y : OnePoint ℂ ↦ μ • y) :=
    (contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) μ).mdifferentiable (by simp)
  { toFun := fun x ↦ μ • f x
    mdifferentiable' := hsmul.comp f.mdifferentiable
    ne_infty' := fun h ↦ by
      obtain ⟨x₁, x₂, hne⟩ := hnc
      have h1 : μ • f x₁ = (∞ : OnePoint ℂ) := congrFun h x₁
      have h2 : μ • f x₂ = (∞ : OnePoint ℂ) := congrFun h x₂
      exact hne ((MulAction.toPerm μ).injective (h1.trans h2.symm)) }

/-- Definition lemma for `Papers.arxiv_2103_07917.pslSmulMero`. -/
theorem pslSmulMero_def (μ : PSL(2, ℂ)) (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    ⇑(pslSmulMero μ f hnc) = fun x ↦ μ • f x := by
  rfl

/-- Pointwise evaluation of `pslSmulMero`. -/
@[simp, grind =]
theorem pslSmulMero_apply (μ : PSL(2, ℂ)) (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) (x : X) :
    pslSmulMero μ f hnc x = μ • f x := by
  rfl

/-- Post-composition by a Möbius transformation `μ : PSL(2, ℂ)` preserves nonconstancy. -/
theorem exists_ne_pslSmulMero (μ : PSL(2, ℂ)) (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    ∃ x₁ x₂, pslSmulMero μ f hnc x₁ ≠ pslSmulMero μ f hnc x₂ := by
  obtain ⟨x₁, x₂, hne⟩ := hnc
  exact ⟨x₁, x₂, fun h ↦ hne ((MulAction.toPerm μ).injective h)⟩

/-- Post-composition by a Möbius transformation `μ : PSL(2, ℂ)` preserves distinctness of
meromorphic functions. -/
theorem pslSmulMero_ne {p q : MeromorphicFunction X} (hpq : p ≠ q) (μ : PSL(2, ℂ))
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂) :
    pslSmulMero μ p hp ≠ pslSmulMero μ q hq := by
  intro h
  apply hpq
  ext x
  exact (MulAction.toPerm μ).injective (DFunLike.congr_fun h x)

/-- Under post-composition by `μ : PSL(2, ℂ)`, shared values translate along `μ • ·`. -/
theorem smul_mem_sharedValues_pslSmulMero {p q : MeromorphicFunction X} (μ : PSL(2, ℂ))
    (hp : ∃ x₁ x₂, p x₁ ≠ p x₂) (hq : ∃ x₁ x₂, q x₁ ≠ q x₂) {α : OnePoint ℂ}
    (hα : α ∈ sharedValues p q) :
    μ • α ∈ sharedValues (pslSmulMero μ p hp) (pslSmulMero μ q hq) := by
  rw [mem_sharedValues] at hα ⊢
  ext x
  simp only [mem_preimage, mem_singleton_iff, pslSmulMero_apply]
  have hinj (u v : OnePoint ℂ) : μ • u = μ • v ↔ u = v :=
    ⟨fun h ↦ (MulAction.toPerm μ).injective h, congrArg (μ • ·)⟩
  rw [hinj, hinj]
  exact (congrArg (x ∈ ·) hα).to_iff

/-- Preimage equivalence for `pslSmulMero` at shifted target subsets. -/
theorem preimage_image_pslSmulMero (μ : PSL(2, ℂ)) (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) (T : Set (OnePoint ℂ)) :
    ⇑(pslSmulMero μ f hnc) ⁻¹' ((fun y ↦ μ • y) '' T) = ⇑f ⁻¹' T := by
  ext x
  simp only [mem_preimage, pslSmulMero_apply, mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ((MulAction.toPerm μ).injective hyx) ▸ hy,
    fun hx ↦ ⟨f x, hx, rfl⟩⟩

end MoebiusAction

section DegreeAndZeros

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- Post-composition by a Möbius transformation `μ : PSL(2, ℂ)` preserves the degree of a
nonconstant meromorphic function. -/
theorem degree_pslSmulMero (μ : PSL(2, ℂ)) (f : MeromorphicFunction X)
    (hnc : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    degree ⇑(pslSmulMero μ f hnc) = degree ⇑f := by
  let φf : FiniteHolomorphicMap X (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hnc
  let e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (OnePoint ℂ) (OnePoint ℂ) ω :=
    Diffeomorph.constSmul 𝓘(ℂ) ω μ
  let φμ : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable (e.mdifferentiable (by simp))
      ⟨((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ), fun h ↦ OnePoint.coe_ne_infty 0 (e.injective h)⟩
  have hcoemu : (⇑φμ : OnePoint ℂ → OnePoint ℂ) = ⇑e :=
    FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hdegμ : degree φμ = 1 := by
    have hfib := degree_eq_fiber_sum φμ (∞ : OnePoint ℂ)
    have h1 : (φμ.finite_fiber (∞ : OnePoint ℂ)).toFinset = {e.symm ∞} := by
      ext y
      simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_singleton,
        hcoemu]
      exact e.eq_symm_apply.symm
    have hm1 : localMultiplicity φμ (e.symm ∞) = 1 :=
      (localMultiplicity_eq_one_iff (.of_forall fun z ↦ φμ.holomorphic z)).2
        ⟨univ, univ_mem, fun a _ b _ hab ↦ by
          have hab' : e a = e b := by
            simpa only [hcoemu] using hab
          exact e.injective hab'⟩
    rw [hfib, h1, Finset.sum_singleton, hm1]
  have hcomp := degree_comp φμ φf
  rw [hdegμ, one_mul] at hcomp
  have hcoephi : (⇑(φμ.comp φf) : X → OnePoint ℂ) = ⇑(pslSmulMero μ f hnc) := by
    funext x
    simp [FiniteHolomorphicMap.coe_comp, hcoemu, φf,
      FiniteHolomorphicMap.coe_ofMDifferentiable, e, Diffeomorph.constSmul_apply]
  have hcoepf : (⇑φf : X → OnePoint ℂ) = ⇑f := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  rw [← hcoephi, ← hcoepf]
  exact hcomp

/-- **Zero-count bound**: any nonzero meromorphic function `h` on a compact connected Riemann
surface `X` has at most `degree ⇑h` distinct zeros. -/
theorem ncard_eq_zero_le_degree (h : MeromorphicFunction X) (hh : h ≠ 0) :
    {x | h x = ((0 : ℂ) : OnePoint ℂ)}.ncard ≤ degree ⇑h := by
  classical
  by_cases hnc : ∃ x₁ x₂, h x₁ ≠ h x₂
  · let φ : FiniteHolomorphicMap X (OnePoint ℂ) :=
      FiniteHolomorphicMap.ofMDifferentiable h.mdifferentiable hnc
    have hcard := card_fiber_add_sum_localMultiplicity_sub_one φ ((0 : ℂ) : OnePoint ℂ)
    rw [← Set.ncard_eq_toFinset_card _ (φ.finite_fiber ((0 : ℂ) : OnePoint ℂ))] at hcard
    have hcoeph : (⇑φ : X → OnePoint ℂ) = ⇑h := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
    have hset : ⇑φ ⁻¹' {((0 : ℂ) : OnePoint ℂ)} = {x | h x = ((0 : ℂ) : OnePoint ℂ)} := by
      ext x
      simp [hcoeph]
    have hncard : (⇑φ ⁻¹' {((0 : ℂ) : OnePoint ℂ)}).ncard =
        {x | h x = ((0 : ℂ) : OnePoint ℂ)}.ncard := congrArg Set.ncard hset
    have hdeg_eq : degree φ = degree ⇑h := congrArg degree hcoeph
    rw [hncard, hdeg_eq] at hcard
    omega
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, algebraMap ℂ (MeromorphicFunction X) c = h := by
      by_contra hnot
      exact hnc (h.exists_apply_ne_of_notMem_range_algebraMap hnot)
    have hc0 : c ≠ 0 := fun h0 ↦ hh (by rw [← hc, h0, map_zero])
    have hemp : {x : X | h x = ((0 : ℂ) : OnePoint ℂ)} = ∅ := by
      ext x
      simp [← hc, coe_algebraMap, hc0]
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _

/-- If `p ≠ q`, `(∞ : OnePoint ℂ) ∉ T`, and `T ⊆ sharedValues p q` (i.e. `⇑p ⁻¹' {α} = ⇑q ⁻¹' {α}`
for every `α ∈ T`), then every point of `⇑p ⁻¹' T` is a zero of `p - q`, so
`(⇑p ⁻¹' T).ncard ≤ degree ⇑(p - q)`. -/
theorem ncard_preimage_le_degree_sub {p q : MeromorphicFunction X} (hpq : p ≠ q)
    {T : Set (OnePoint ℂ)} (hinf : (∞ : OnePoint ℂ) ∉ T) (hT : T ⊆ sharedValues p q) :
    (⇑p ⁻¹' T).ncard ≤ degree ⇑(p - q) := by
  have hpq0 : p - q ≠ 0 := sub_ne_zero.2 hpq
  have hsub : ⇑p ⁻¹' T ⊆ {x | (p - q) x = ((0 : ℂ) : OnePoint ℂ)} := by
    intro x hxp
    have hsha : p x ∈ sharedValues p q := hT hxp
    rw [mem_sharedValues] at hsha
    have hxq : q x = p x := by
      have hx_in : x ∈ ⇑q ⁻¹' {p x} := hsha ▸ (rfl : p x = p x)
      exact hx_in
    have hpfin : p x ≠ (∞ : OnePoint ℂ) := fun hpi ↦ hinf (hpi ▸ hxp)
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hpfin
    have hq_val : q x = (a : OnePoint ℂ) := hxq.trans ha.symm
    change (p - q) x = ((0 : ℂ) : OnePoint ℂ)
    rw [sub_apply_of_eq_coe ha.symm hq_val, sub_self]
  exact (Set.ncard_le_ncard hsub (finite_setOf_eq_zero hpq0)).trans
    (ncard_eq_zero_le_degree (p - q) hpq0)

end DegreeAndZeros

end Papers.arxiv_2103_07917

end
