module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Istances and Br\o ndsted's
   variational principle", arXiv:2104.08176, https://arxiv.org/abs/2104.08176. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Order.Zorn
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Istances, Induced Transitive Relations, and Maximal Chains

Foundational definitions and basic structural lemmas for Pasicki's theory of $\mathcal{U}$-istances
on uniform spaces (`arXiv:2104.08176`).

## Main declarations

- `Papers.arxiv_2104_08176.IsQCauchySeq`: Cauchy sequences in `(X, q)` (Definition 1).
- `Papers.arxiv_2104_08176.IsIstance`: $\mathcal{U}$-istances on a uniform space `(X, 𝓤 X)`
  (Definition 2).
- `Papers.arxiv_2104_08176.IsIstance.eq_of_eq_zero`: point separation `q x y = 0 → q y x = 0 →
  x = y` for $\mathcal{U}$-istances on Hausdorff uniform spaces (Proposition 3).
- `Papers.arxiv_2104_08176.istanceRel`: the relation `ψ y + q y x - ψ x ≤ 0`, together with its
  transitivity and antisymmetry under separation.
- `Papers.arxiv_2104_08176.IsSmallestIn`, `Papers.arxiv_2104_08176.minSet`,
  `Papers.arxiv_2104_08176.sublevelSet`, `Papers.arxiv_2104_08176.exists_isMaxChain_mem`:
  smallest elements of chains, global minimizer sets, sublevel sets, and Zorn existence of
  maximal chains containing a prescribed point.

## Source correspondence

- `main.tex` (`arXiv:2104.08176`):
  - ``: `IsQCauchySeq`
  - ``, ``, ``, ``, ``: `IsIstance`
  - ``, ``: `IsIstance.eq_of_eq_zero`
  - ``: `istanceRel`, `istanceRel_trans`
  - ``: `minSet`
  - ``: `sublevelSet`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_08176

open Filter Set Topology
open scoped Uniformity

/-! ### Cauchy Sequences in `(X, q)` and `𝓤`-Istances -/

section IstanceDefs

/-- A sequence `x : ℕ → X` is a *Cauchy sequence in `(X, q)`* if for every `ε > 0` there exists
`n₀ : ℕ` such that `q (x n) (x m) < ε` whenever `n₀ < m` and `m < n`. -/
def IsQCauchySeq {X : Type*} (q : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ < m → m < n → q (x n) (x m) < ε

/-- Definitional unfolding of `IsQCauchySeq`. -/
theorem isQCauchySeq_def {X : Type*} (q : X → X → ℝ) (x : ℕ → X) :
    IsQCauchySeq q x =
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ < m → m < n → q (x n) (x m) < ε) := by
  rw [IsQCauchySeq]

/-- Logical characterization of `IsQCauchySeq`. -/
@[simp, grind =]
theorem isQCauchySeq_iff {X : Type*} (q : X → X → ℝ) (x : ℕ → X) :
    IsQCauchySeq q x ↔
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ < m → m < n → q (x n) (x m) < ε :=
  Iff.rfl

/-- Rescaling by a positive constant `c > 0` preserves Cauchy sequences in `(X, q)`. -/
theorem IsQCauchySeq.of_const_mul {X : Type*} {q : X → X → ℝ} {c : ℝ} (hc : 0 < c)
    {x : ℕ → X} (hx : IsQCauchySeq (fun u v : X ↦ c * q u v) x) :
    IsQCauchySeq q x := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hx (c * ε) (mul_pos hc hε)
  refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
  exact lt_of_mul_lt_mul_left (hn₀ m n hm hmn) hc.le

/-- A mapping `q : X → X → ℝ` on a uniform space `X` is a *`𝓤`-istance* in `X` if `q` is
nonnegative, satisfies the triangle inequality `q z x ≤ q z y + q y x`, is lower semicontinuous
in its first argument `z ↦ q z x`, and every Cauchy sequence in `(X, q)` is a Cauchy sequence
in `(X, 𝓤 X)`. -/
def IsIstance {X : Type*} [UniformSpace X] (q : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ q x y) ∧
  (∀ x y z : X, q z x ≤ q z y + q y x) ∧
  (∀ x : X, LowerSemicontinuous (fun z : X ↦ q z x)) ∧
  (∀ x : ℕ → X, IsQCauchySeq q x → CauchySeq x)

/-- Definitional unfolding of `IsIstance`. -/
theorem isIstance_def {X : Type*} [UniformSpace X] (q : X → X → ℝ) :
    IsIstance q =
      ((∀ x y : X, 0 ≤ q x y) ∧
       (∀ x y z : X, q z x ≤ q z y + q y x) ∧
       (∀ x : X, LowerSemicontinuous (fun z : X ↦ q z x)) ∧
       (∀ x : ℕ → X, IsQCauchySeq q x → CauchySeq x)) := by
  rw [IsIstance]

/-- Logical characterization of `IsIstance`. -/
@[simp, grind =]
theorem isIstance_iff {X : Type*} [UniformSpace X] (q : X → X → ℝ) :
    IsIstance q ↔
      (∀ x y : X, 0 ≤ q x y) ∧
      (∀ x y z : X, q z x ≤ q z y + q y x) ∧
      (∀ x : X, LowerSemicontinuous (fun z : X ↦ q z x)) ∧
      (∀ x : ℕ → X, IsQCauchySeq q x → CauchySeq x) :=
  Iff.rfl

/-- Every `𝓤`-istance takes nonnegative real values. -/
theorem IsIstance.nonneg {X : Type*} [UniformSpace X] {q : X → X → ℝ} (hq : IsIstance q)
    (x y : X) : 0 ≤ q x y :=
  hq.1 x y

/-- Every `𝓤`-istance satisfies the triangle inequality `q z x ≤ q z y + q y x`. -/
theorem IsIstance.triangle {X : Type*} [UniformSpace X] {q : X → X → ℝ} (hq : IsIstance q)
    (x y z : X) : q z x ≤ q z y + q y x :=
  hq.2.1 x y z

/-- For every `x : X`, `z ↦ q z x` is lower semicontinuous when `q` is a `𝓤`-istance. -/
theorem IsIstance.lowerSemicontinuous {X : Type*} [UniformSpace X] {q : X → X → ℝ}
    (hq : IsIstance q) (x : X) : LowerSemicontinuous (fun z : X ↦ q z x) :=
  hq.2.2.1 x

/-- Every Cauchy sequence in `(X, q)` is a Cauchy sequence in `(X, 𝓤 X)`. -/
theorem IsIstance.cauchySeq {X : Type*} [UniformSpace X] {q : X → X → ℝ} (hq : IsIstance q)
    {x : ℕ → X} (hx : IsQCauchySeq q x) : CauchySeq x :=
  hq.2.2.2 x hx

/-- Positive scalar multiples of a `𝓤`-istance are again `𝓤`-istances. -/
theorem IsIstance.const_mul {X : Type*} [UniformSpace X] {q : X → X → ℝ} (hq : IsIstance q)
    {ε : ℝ} (hε : 0 < ε) : IsIstance (fun u v : X ↦ ε * q u v) := by
  refine ⟨fun x y ↦ mul_nonneg hε.le (hq.nonneg x y), fun x y z ↦ ?_, fun x ↦ ?_,
    fun u hu ↦ hq.cauchySeq (hu.of_const_mul hε)⟩
  · calc ε * q z x ≤ ε * (q z y + q y x) := mul_le_mul_of_nonneg_left (hq.triangle x y z) hε.le
      _ = ε * q z y + ε * q y x := mul_add ε (q z y) (q y x)
  · exact (continuous_const.mul continuous_id).comp_lowerSemicontinuous
      (hq.lowerSemicontinuous x) fun _ _ h ↦ mul_le_mul_of_nonneg_left h hε.le

/-- Restricting a `𝓤`-istance `q` to any subset `S : Set X` yields a `𝓤`-istance on `S`. -/
theorem IsIstance.restrict {X : Type*} [UniformSpace X] {q : X → X → ℝ} (hq : IsIstance q)
    (S : Set X) : IsIstance (fun u v : S ↦ q u v) := by
  refine ⟨fun u v ↦ hq.nonneg u v, fun u v w ↦ hq.triangle u v w, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · exact (hq.lowerSemicontinuous u).comp continuous_subtype_val
  · rw [CauchySeq, ← isUniformEmbedding_subtype_val.isUniformInducing.cauchy_map_iff,
      Filter.map_map]
    exact hq.cauchySeq fun ε hε ↦ hu ε hε

/-- On a Hausdorff uniform space, any `𝓤`-istance `q` satisfies
`q x y = 0 → q y x = 0 → x = y`. -/
theorem IsIstance.eq_of_eq_zero {X : Type*} [UniformSpace X] [T2Space X]
    {q : X → X → ℝ} (hq : IsIstance q) {x y : X} (hxy : q x y = 0) (hyx : q y x = 0) :
    x = y := by
  have hxx : q x x = 0 :=
    le_antisymm (by linarith [hq.triangle x y x]) (hq.nonneg x x)
  have hyy : q y y = 0 :=
    le_antisymm (by linarith [hq.triangle y x y]) (hq.nonneg y y)
  let u : ℕ → X := fun n ↦ if n % 2 = 0 then x else y
  have hu_zero : ∀ m n : ℕ, q (u n) (u m) = 0 := by
    intro m n
    by_cases hn : n % 2 = 0 <;> by_cases hm : m % 2 = 0
    · simp [u, hn, hm, hxx]
    · simp [u, hn, hm, hxy]
    · simp [u, hn, hm, hyx]
    · simp [u, hn, hm, hyy]
  have hu_qcauchy : IsQCauchySeq q u :=
    fun ε hε ↦ ⟨0, fun m n _ _ ↦ (hu_zero m n).symm ▸ hε⟩
  have hu_cauchy : CauchySeq u := hq.cauchySeq hu_qcauchy
  refine eq_of_uniformity fun {U} hU ↦ ?_
  obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu_cauchy U hU
  have heven : u (2 * N) = x := by simp [u]
  have hodd : u (2 * N + 1) = y := by simp [u]
  rw [← heven, ← hodd]
  exact hN (2 * N) (by omega) (2 * N + 1) (by omega)


end IstanceDefs

/-! ### Induced Relation, Smallest Elements, and Maximal Chains -/

section OrderAndChains

/-- The relation `y ≼ x` induced by `q : X → X → ℝ` and `ψ : X → ℝ`:
`ψ y + q y x - ψ x ≤ 0`. -/
def istanceRel {X : Type*} (q : X → X → ℝ) (ψ : X → ℝ) (y x : X) : Prop :=
  ψ y + q y x - ψ x ≤ 0

/-- Definitional unfolding of `istanceRel`. -/
theorem istanceRel_def {X : Type*} (q : X → X → ℝ) (ψ : X → ℝ) (y x : X) :
    istanceRel q ψ y x = (ψ y + q y x - ψ x ≤ 0) := by
  rw [istanceRel]

/-- Logical characterization of `istanceRel`. -/
@[simp, grind =]
theorem istanceRel_iff {X : Type*} (q : X → X → ℝ) (ψ : X → ℝ) (y x : X) :
    istanceRel q ψ y x ↔ ψ y + q y x - ψ x ≤ 0 :=
  Iff.rfl

/-- Transitivity of `istanceRel q ψ` under the triangle inequality `q z x ≤ q z y + q y x`. -/
theorem istanceRel.trans {X : Type*} {q : X → X → ℝ}
    (htri : ∀ x y z : X, q z x ≤ q z y + q y x) {ψ : X → ℝ} {z y x : X}
    (hzy : istanceRel q ψ z y) (hyx : istanceRel q ψ y x) :
    istanceRel q ψ z x := by
  rw [istanceRel_iff] at hzy hyx ⊢
  linarith [htri x y z]

/-- Typeclass witness that `istanceRel q ψ` is transitive when `q` satisfies the triangle
inequality. -/
theorem istanceRel_trans {X : Type*} {q : X → X → ℝ}
    (htri : ∀ x y z : X, q z x ≤ q z y + q y x) (ψ : X → ℝ) :
    IsTrans X (istanceRel q ψ) where
  trans _ _ _ hzy hyx := istanceRel.trans htri hzy hyx

/-- Antisymmetry of `istanceRel q ψ` when `q` is a `𝓤`-istance satisfying point separation
`q x y = 0 → x = y` or `X` is Hausdorff. -/
theorem istanceRel.eq_of_antisymm {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} {x y : X} (hxy : istanceRel q ψ x y) (hyx : istanceRel q ψ y x) :
    x = y := by
  rw [istanceRel_iff] at hxy hyx
  have hsum : q x y + q y x ≤ 0 := by linarith
  have h1 : q x y = 0 := le_antisymm (by linarith [hq.nonneg y x]) (hq.nonneg x y)
  have h2 : q y x = 0 := le_antisymm (by linarith [hq.nonneg x y]) (hq.nonneg y x)
  rcases hq_sep with hsep | ht2
  · exact hsep x y h1
  · exact @IsIstance.eq_of_eq_zero X _ ht2 q hq x y h1 h2

/-- An element `x` is a *smallest element* of `A : Set X` with respect to `r : X → X → Prop` if
`x ∈ A` and `r x y` for every `y ∈ A` with `y ≠ x`. -/
def IsSmallestIn {X : Type*} (r : X → X → Prop) (A : Set X) (x : X) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ≠ x → r x y

/-- Definitional unfolding of `IsSmallestIn`. -/
theorem isSmallestIn_def {X : Type*} (r : X → X → Prop) (A : Set X) (x : X) :
    IsSmallestIn r A x = (x ∈ A ∧ ∀ y ∈ A, y ≠ x → r x y) := by
  rw [IsSmallestIn]

/-- Logical characterization of `IsSmallestIn`. -/
@[simp, grind =]
theorem isSmallestIn_iff {X : Type*} (r : X → X → Prop) (A : Set X) (x : X) :
    IsSmallestIn r A x ↔ x ∈ A ∧ ∀ y ∈ A, y ≠ x → r x y :=
  Iff.rfl

/-- A smallest element of `A` belongs to `A`. -/
theorem IsSmallestIn.mem {X : Type*} {r : X → X → Prop} {A : Set X} {x : X}
    (hx : IsSmallestIn r A x) : x ∈ A :=
  hx.1

/-- A smallest element `x` of `A` precedes every distinct `y ∈ A`. -/
theorem IsSmallestIn.rel {X : Type*} {r : X → X → Prop} {A : Set X} {x : X}
    (hx : IsSmallestIn r A x) {y : X} (hy : y ∈ A) (hyx : y ≠ x) : r x y :=
  hx.2 y hy hyx

/-- Uniqueness of a smallest element of `A` for `istanceRel q ψ` under separation. -/
theorem IsSmallestIn.unique_of_sep {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} {A : Set X} {x x' : X}
    (hx : IsSmallestIn (istanceRel q ψ) A x) (hx' : IsSmallestIn (istanceRel q ψ) A x') :
    x' = x := by
  by_contra hne
  exact hne (istanceRel.eq_of_antisymm hq hq_sep (hx'.rel hx.mem (Ne.symm hne))
    (hx.rel hx'.mem hne))

/-- The global minimizer locus `B = {z : X | ψ z = sInf (Set.range ψ)}` of `ψ : X → ℝ`. -/
def minSet {X : Type*} (ψ : X → ℝ) : Set X :=
  {z : X | ψ z = sInf (Set.range ψ)}

/-- Definitional unfolding of `minSet`. -/
theorem minSet_def {X : Type*} (ψ : X → ℝ) :
    minSet ψ = {z : X | ψ z = sInf (Set.range ψ)} := by
  rw [minSet]

/-- Membership characterization for `minSet`. -/
@[simp, grind =]
theorem mem_minSet_iff {X : Type*} (ψ : X → ℝ) (z : X) :
    z ∈ minSet ψ ↔ ψ z = sInf (Set.range ψ) :=
  Iff.rfl

/-- The `α`-sublevel set `ψ_α = {z : X | ψ z ≤ α}` of `ψ : X → ℝ`. -/
def sublevelSet {X : Type*} (ψ : X → ℝ) (α : ℝ) : Set X :=
  {z : X | ψ z ≤ α}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {X : Type*} (ψ : X → ℝ) (α : ℝ) :
    sublevelSet ψ α = {z : X | ψ z ≤ α} := by
  rw [sublevelSet]

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {X : Type*} (ψ : X → ℝ) (α : ℝ) (z : X) :
    z ∈ sublevelSet ψ α ↔ ψ z ≤ α :=
  Iff.rfl

/-- Every point `x₀ : X` belongs to a maximal chain for any relation `r : X → X → Prop`. -/
theorem exists_isMaxChain_mem {X : Type*} (r : X → X → Prop) (x₀ : X) :
    ∃ A : Set X, x₀ ∈ A ∧ IsMaxChain r A := by
  let S : Set (Set X) := {C : Set X | IsChain r C}
  have hS_union : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc_chain _
    refine ⟨⋃₀ c, fun a ⟨s₁, hs₁, ha⟩ b ⟨s₂, hs₂, hb⟩ hab ↦ ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rcases hc_chain.total hs₁ hs₂ with h12 | h21
    · exact hcS hs₂ (h12 ha) hb hab
    · exact hcS hs₁ ha (h21 hb) hab
  obtain ⟨A, hx₀A, hA_max⟩ := zorn_subset_nonempty S hS_union {x₀} IsChain.singleton
  exact ⟨A, hx₀A (mem_singleton x₀), maximal_isChain_iff.mp hA_max⟩

end OrderAndChains

end Papers.arxiv_2104_08176
