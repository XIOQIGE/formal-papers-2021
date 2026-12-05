module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.CompactOpen

import Mathlib.Order.Interval.Finset.Fin

/-!
# The Infinite Bruhat Order

This module formalizes under standard Lean axioms the topological and order-theoretic theory of the
infinite symmetric group `Equiv.Perm ℕ` and general permutation groups `Equiv.Perm I` from Section
9 of Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`),
identifying `(ω + 1)_s` with `0`-indexed `ℕ`.

## Main declarations

* `Equiv.Perm.pointwiseTopology`: the subspace topology on `Equiv.Perm I` induced from the product
  topology on `I → I` with discrete codomain `⊥ : TopologicalSpace I`, bridged to
  `ContinuousMap.compactOpen` via `Equiv.Perm.pointwiseTopology_eq_induced_compactOpen` and
  `Equiv.Perm.pointwiseTopology_eq_induced_compactOpen_bot`.
* `Equiv.Perm.tendsto_pointwiseTopology_iff_eventually_eq_on_Iic`: sequential convergence in
  `pointwiseTopology ℕ` is equivalent to eventual pointwise agreement on every initial interval
  `{0, …, m}`.
* `Equiv.Perm.tendsto_inv_pointwiseTopology`: sequential convergence in `pointwiseTopology ℕ` is
  preserved by group inversion.
* `Equiv.Perm.infiniteSupportPerm`: explicit fixed-point-free permutation of `ℕ` (`0 ↦ 2`,
  `1 ↦ 0`, `2k ↦ 2k + 2`, `2k + 3 ↦ 2k + 1`) having infinite support.
* `Equiv.Perm.FinsetCardLE`, `Equiv.Perm.BruhatLE`, `Equiv.Perm.BruhatLT`,
  `Equiv.Perm.bruhatPartialOrder`: the dominance partial order on `n`-element subsets of `ℕ` and
  the induced infinite Bruhat partial order on `Equiv.Perm ℕ` with bottom element `1`.
* `Equiv.Perm.tableauEntry` and `Equiv.Perm.bruhatLE_iff_tableauEntry`: the Young tableau
  criterion for the infinite Bruhat order.
* `Equiv.Perm.permSubmatrixCount`, `Equiv.Perm.bruhatUpperLeftCount`,
  `Equiv.Perm.bruhatLowerLeftCount`, `Equiv.Perm.bruhatLE_iff_upperLeftCount`, and
  `Equiv.Perm.bruhatLE_iff_lowerLeftCount`: permutation submatrix counts and upper-left /
  lower-left region criteria for the infinite Bruhat order.
* `Equiv.Perm.firstDiff`, `Equiv.Perm.apply_firstDiff_lt_of_bruhatLT`,
  `Equiv.Perm.bruhatLT_mul_swap_iff`, `Equiv.Perm.exists_gt_bruhatLE_mul_swap`,
  `Equiv.Perm.exists_mulSwapFin_firstDiff_lt`, and
  `Equiv.Perm.exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT`: first differing index `d(σ, τ)`,
  right multiplication by transpositions, and the finite-or-convergent infinite descending
  transposition chain dichotomy in the infinite Bruhat order.
* `Equiv.Perm.one_bruhatLT_infiniteSupportPerm`,
  `Equiv.Perm.not_exists_mulSwapFin_infiniteSupportPerm_eq_one`, and
  `Equiv.Perm.exists_mulSwapSeq_infiniteSupportPerm_tendsto_one`: concrete intended-domain
  witness showing that the infinite-chain branch of the dichotomy is strictly necessary.

## Source correspondence

* Section `\label{sec: the infinite bruhat order}` (`AG_Paper.tex`, lines 2238–2425):
  - Compact-open / pointwise topology on `Perm(I)` (line 2251): `Equiv.Perm.pointwiseTopology`,
    `Equiv.Perm.pointwiseTopology_eq_induced_compactOpen`,
    `Equiv.Perm.pointwiseTopology_eq_induced_compactOpen_bot`.
  - Sequential convergence characterization (Proposition, line 2256):
    `Equiv.Perm.tendsto_pointwiseTopology_iff_eventually_eq_on_Iic`.
  - `\label{cor: inverse of a convergent sequence is convergent}` (line 2270):
    `Equiv.Perm.tendsto_inv_pointwiseTopology`.
  - Infinite-support permutation example `ρ` (lines 2280, 2294):
    `Equiv.Perm.infiniteSupportPerm`, `Equiv.Perm.infinite_support_infiniteSupportPerm`.
  - Subset dominance and infinite Bruhat order (line 2290): `Equiv.Perm.FinsetCardLE`,
    `Equiv.Perm.finsetCardPartialOrder`, `Equiv.Perm.BruhatLE`, `Equiv.Perm.BruhatLT`,
    `Equiv.Perm.bruhatPartialOrder`, `Equiv.Perm.one_bruhatLE`.
  - Tableau criterion (Note, line 2293): `Equiv.Perm.tableauEntry`,
    `Equiv.Perm.bruhatLE_iff_tableauEntry`.
  - Submatrix region counts (line 2304): `Equiv.Perm.permSubmatrixCount`,
    `Equiv.Perm.bruhatUpperLeftCount`, `Equiv.Perm.bruhatLowerLeftCount`,
    `Equiv.Perm.bruhatLowerLeftCount_zero`, `Equiv.Perm.bruhatLowerLeftCount_succ_add`.
  - `\label{prop: region criterion for bruhat order}` (line 2306):
    `Equiv.Perm.bruhatLE_iff_upperLeftCount`, `Equiv.Perm.bruhatLE_iff_lowerLeftCount`.
  - Minimal differing index `d(σ, τ)` (line 2326): `Equiv.Perm.firstDiff`,
    `Equiv.Perm.firstDiff_spec`, `Equiv.Perm.apply_eq_of_lt_firstDiff`,
    `Equiv.Perm.isLeast_support_inv_mul_firstDiff`.
  - `\label{lem: less than in bruhat implies first differing place less than}` (line 2331):
    `Equiv.Perm.apply_firstDiff_lt_of_bruhatLT`.
  - `\label{lem: composing with a transposition in the bruhat order}` (line 2341):
    `Equiv.Perm.bruhatLT_mul_swap_iff`.
  - `\label{lem: going down in bruhat using transpositions}` (line 2355):
    `Equiv.Perm.exists_gt_bruhatLE_mul_swap`.
  - `\label{cor: can make the support of a lower permutation smaller by applying transpositions}`
    (line 2390): `Equiv.Perm.exists_mulSwapFin_firstDiff_lt`.
  - `\label{prop: going infinitely far down in the bruhat order}` (line 2404):
    `Equiv.Perm.exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT`.

## Formalization Notes

None.

## Implementation notes

* Formalization note on
  `\label{cor: can make the support of a lower permutation smaller by applying transpositions}`
  (`AG_Paper.tex`, line 2390): the text defines `d(σ, ρ) = min Supp(σ⁻¹ ρ)` only when `σ ≠ ρ`
  (line 2326). When `σ` is already reached by the finite transposition product `τ t₁ ⋯ tₙ` (for
  example `σ = 1` and `τ = (0, 1)`, between which no strictly intermediate permutation exists in
  Bruhat order), `τ t₁ ⋯ tₙ = σ` holds directly and `Supp(σ⁻¹ (τ t₁ ⋯ tₙ))` is empty; this terminal
  equality case is accounted for explicitly when invoking the corollary in the proof of
  `\label{prop: going infinitely far down in the bruhat order}` (line 2417). Accordingly,
  `Equiv.Perm.exists_mulSwapFin_firstDiff_lt` records pointwise agreement on `{0, …, d(σ, τ)}` and
  concludes `firstDiff h.2 < firstDiff h'` guarded by `h' : σ ≠ mulSwapFin τ p q (Fin.last n)`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2112_00327
namespace Equiv.Perm
open _root_.Equiv.Perm

/-! ### Pointwise / Compact-Open Topology on Permutations -/

section PointwiseTopology

/-- The topology on `Equiv.Perm I` induced along `(⇑) : Equiv.Perm I → (I → I)` from the product
topology on `I → I` where `I` carries the discrete topology `⊥`. -/
@[instance_reducible]
def pointwiseTopology (I : Type*) : TopologicalSpace (Equiv.Perm I) :=
  TopologicalSpace.induced ((⇑) : Equiv.Perm I → I → I)
    (@Pi.topologicalSpace I (fun _ ↦ I) (fun _ ↦ ⊥))

/-- Definitional unfolding of `Equiv.Perm.pointwiseTopology`. -/
theorem pointwiseTopology_def (I : Type*) :
    pointwiseTopology I =
      TopologicalSpace.induced ((⇑) : Equiv.Perm I → I → I)
        (@Pi.topologicalSpace I (fun _ ↦ I) (fun _ ↦ ⊥)) :=
  rfl

/-- When `I` carries a discrete topology, `Equiv.Perm.pointwiseTopology I` coincides with the
subspace topology induced from the ambient product topology `Pi.topologicalSpace` on `I → I`. -/
theorem pointwiseTopology_eq_induced_pi {I : Type*} [tI : TopologicalSpace I]
    [DiscreteTopology I] :
    pointwiseTopology I =
      TopologicalSpace.induced ((⇑) : Equiv.Perm I → I → I) Pi.topologicalSpace := by
  have ht : tI = ⊥ := DiscreteTopology.eq_bot
  subst ht
  rfl

/-- When `I` carries a discrete topology, every permutation defines a continuous self-map of `I`,
and `Equiv.Perm.pointwiseTopology I` coincides with the subspace topology induced from
`ContinuousMap.compactOpen` on `C(I, I)`. -/
theorem pointwiseTopology_eq_induced_compactOpen {I : Type*} [TopologicalSpace I]
    [DiscreteTopology I] :
    pointwiseTopology I =
      TopologicalSpace.induced
        (fun σ : Equiv.Perm I ↦ (⟨⇑σ, continuous_of_discreteTopology⟩ : C(I, I)))
        ContinuousMap.compactOpen := by
  rw [pointwiseTopology_eq_induced_pi]
  have hcoe :
      (ContinuousMap.compactOpen : TopologicalSpace C(I, I)) =
        TopologicalSpace.induced ((⇑) : C(I, I) → I → I) Pi.topologicalSpace :=
    ContinuousMap.homeoFnOfDiscrete.isEmbedding.eq_induced
  rw [hcoe, induced_compose]
  rfl

/-- Unconditional bridge identifying `Equiv.Perm.pointwiseTopology I` with the subspace topology
induced from `ContinuousMap.compactOpen` when `I` is equipped with `⊥ : TopologicalSpace I`. -/
theorem pointwiseTopology_eq_induced_compactOpen_bot (I : Type*) :
    pointwiseTopology I =
      TopologicalSpace.induced
        (fun σ : Equiv.Perm I ↦ (@ContinuousMap.mk I I ⊥ ⊥ (⇑σ) continuous_bot))
        (@ContinuousMap.compactOpen I I ⊥ ⊥) := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  exact pointwiseTopology_eq_induced_compactOpen

/-- Neighborhoods in `Equiv.Perm.pointwiseTopology I` are pulled back from pointwise pure
filters. -/
theorem nhds_pointwiseTopology (I : Type*) (σ : Equiv.Perm I) :
    @nhds (Equiv.Perm I) (pointwiseTopology I) σ =
      Filter.comap ((⇑) : Equiv.Perm I → I → I) (Filter.pi fun i ↦ pure (σ i)) := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  change @nhds (Equiv.Perm I) (TopologicalSpace.induced (⇑) Pi.topologicalSpace) σ = _
  rw [nhds_induced, nhds_pi]
  simp only [nhds_discrete]

/-- A family `u : α → Equiv.Perm I` tends to `σ` in `pointwiseTopology I` along a filter `l` if
and only if `u a i = σ i` eventually along `l` for each `i : I`. -/
@[grind =]
theorem tendsto_pointwiseTopology_iff {α I : Type*} {l : Filter α} {u : α → Equiv.Perm I}
    {σ : Equiv.Perm I} :
    Filter.Tendsto u l (@nhds (Equiv.Perm I) (pointwiseTopology I) σ) ↔
      ∀ i : I, ∀ᶠ a in l, u a i = σ i := by
  rw [nhds_pointwiseTopology, Filter.tendsto_comap_iff, Filter.tendsto_pi]
  simp only [Function.comp_def, Filter.tendsto_pure]

/-- Pointwise evaluation `(σ ↦ σ i)` is continuous from `pointwiseTopology I` to discrete `I`. -/
theorem continuous_apply_pointwiseTopology {I : Type*} (i : I) :
    @Continuous (Equiv.Perm I) I (pointwiseTopology I) ⊥ (fun σ ↦ σ i) := by
  let _ : TopologicalSpace I := ⊥
  let _ : TopologicalSpace (Equiv.Perm I) := pointwiseTopology I
  exact (_root_.continuous_apply i).comp continuous_induced_dom

/-- Group inversion is continuous on `Equiv.Perm I` for `pointwiseTopology I`. -/
theorem continuous_inv_pointwiseTopology (I : Type*) :
    @Continuous (Equiv.Perm I) (Equiv.Perm I) (pointwiseTopology I) (pointwiseTopology I)
      Inv.inv := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  let _ : TopologicalSpace (Equiv.Perm I) := pointwiseTopology I
  rw [continuous_induced_rng, continuous_pi_iff]
  intro i
  rw [continuous_discrete_rng]
  intro j
  convert (isOpen_discrete ({i} : _root_.Set I)).preimage
    (continuous_apply_pointwiseTopology j) using 1
  ext σ
  simp only [_root_.Set.mem_preimage, _root_.Set.mem_singleton_iff, Function.comp_apply,
    Equiv.Perm.inv_def]
  exact σ.symm_apply_eq.trans eq_comm

/-- A sequence `u : ℕ → Equiv.Perm ℕ` converges to `σ : Equiv.Perm ℕ` in
`Equiv.Perm.pointwiseTopology ℕ` if and only if for every `m : ℕ` there exists `N : ℕ` such that
`u n ℓ = σ ℓ` for all `n ≥ N` and `ℓ ≤ m`. -/
theorem tendsto_pointwiseTopology_iff_eventually_eq_on_Iic {u : ℕ → Equiv.Perm ℕ}
    {σ : Equiv.Perm ℕ} :
    Filter.Tendsto u Filter.atTop (@nhds (Equiv.Perm ℕ) (pointwiseTopology ℕ) σ) ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ ≤ m, u n ℓ = σ ℓ := by
  rw [tendsto_pointwiseTopology_iff]
  constructor
  · intro hu m
    have hall : ∀ᶠ n in Filter.atTop, ∀ ℓ ∈ Finset.Iic m, u n ℓ = σ ℓ :=
      (Finset.Iic m).eventually_all.mpr fun ℓ _ ↦ hu ℓ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
    exact ⟨N, fun n hn ℓ hℓ ↦ hN n hn ℓ (Finset.mem_Iic.mpr hℓ)⟩
  · intro hu i
    obtain ⟨N, hN⟩ := hu i
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN n hn i le_rfl⟩

/-- If a sequence `u : ℕ → Equiv.Perm ℕ` converges to `σ` in `Equiv.Perm.pointwiseTopology ℕ`,
then the sequence of inverses `fun n ↦ (u n)⁻¹` converges to `σ⁻¹` in
`Equiv.Perm.pointwiseTopology ℕ`. -/
theorem tendsto_inv_pointwiseTopology {u : ℕ → Equiv.Perm ℕ} {σ : Equiv.Perm ℕ}
    (hu : Filter.Tendsto u Filter.atTop (@nhds (Equiv.Perm ℕ) (pointwiseTopology ℕ) σ)) :
    Filter.Tendsto (fun n ↦ (u n)⁻¹) Filter.atTop
      (@nhds (Equiv.Perm ℕ) (pointwiseTopology ℕ) σ⁻¹) := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := pointwiseTopology ℕ
  exact (continuous_inv_pointwiseTopology ℕ).continuousAt.tendsto.comp hu

/-- If `u` converges to `σ` in `pointwiseTopology ℕ`, then for each `m : ℕ` both `u n` and
`(u n)⁻¹` eventually agree with `σ` and `σ⁻¹` on `{0, …, m}`. -/
theorem eventually_apply_and_inv_apply_eq_of_tendsto_pointwiseTopology {u : ℕ → Equiv.Perm ℕ}
    {σ : Equiv.Perm ℕ}
    (hu : Filter.Tendsto u Filter.atTop (@nhds (Equiv.Perm ℕ) (pointwiseTopology ℕ) σ))
    (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ℓ ≤ m, u n ℓ = σ ℓ ∧ (u n)⁻¹ ℓ = σ⁻¹ ℓ := by
  obtain ⟨N₁, hN₁⟩ := tendsto_pointwiseTopology_iff_eventually_eq_on_Iic.mp hu m
  obtain ⟨N₂, hN₂⟩ :=
    tendsto_pointwiseTopology_iff_eventually_eq_on_Iic.mp (tendsto_inv_pointwiseTopology hu) m
  exact ⟨max N₁ N₂, fun n hn ℓ hℓ ↦
    ⟨hN₁ n (le_of_max_le_left hn) ℓ hℓ, hN₂ n (le_of_max_le_right hn) ℓ hℓ⟩⟩

/-- Concrete infinite-support permutation of `ℕ` (matching Gallup's `1`-indexed `ρ` under the
canonical order isomorphism `{1, 2, …} ≃o ℕ`): sends `2k ↦ 2k + 2`, `1 ↦ 0`, and
`2k + 3 ↦ 2k + 1`. -/
def infiniteSupportPerm : Equiv.Perm ℕ where
  toFun n := if n % 2 = 0 then n + 2 else if n = 1 then 0 else n - 2
  invFun m := if m = 0 then 1 else if m % 2 = 0 then m - 2 else m + 2
  left_inv n := by
    by_cases hn0 : n % 2 = 0
    · have h1 : n + 2 ≠ 0 := by omega
      have h2 : (n + 2) % 2 = 0 := by omega
      simp only [hn0, ↓reduceIte, h1, h2]
      omega
    · by_cases hn1 : n = 1
      · subst hn1; rfl
      · have h1 : n - 2 ≠ 0 := by omega
        have h2 : ¬ (n - 2) % 2 = 0 := by omega
        simp only [hn0, hn1, ↓reduceIte, h1, h2]
        omega
  right_inv m := by
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · by_cases hm2 : m % 2 = 0
      · have h1 : (m - 2) % 2 = 0 := by omega
        simp only [hm0, hm2, ↓reduceIte, h1]
        omega
      · have h1 : ¬ (m + 2) % 2 = 0 := by omega
        have h2 : m + 2 ≠ 1 := by omega
        simp only [hm0, hm2, ↓reduceIte, h1, h2]
        omega

/-- Definitional formula for `Equiv.Perm.infiniteSupportPerm` on `n : ℕ`. -/
theorem infiniteSupportPerm_def (n : ℕ) :
    infiniteSupportPerm n = if n % 2 = 0 then n + 2 else if n = 1 then 0 else n - 2 :=
  rfl

@[simp, grind =]
theorem infiniteSupportPerm_zero : infiniteSupportPerm 0 = 2 := rfl

@[simp, grind =]
theorem infiniteSupportPerm_one : infiniteSupportPerm 1 = 0 := rfl

@[simp, grind =]
theorem infiniteSupportPerm_two_mul (k : ℕ) : infiniteSupportPerm (2 * k) = 2 * k + 2 := by
  rw [infiniteSupportPerm_def]
  split_ifs <;> omega

@[simp, grind =]
theorem infiniteSupportPerm_two_mul_add_three (k : ℕ) :
    infiniteSupportPerm (2 * k + 3) = 2 * k + 1 := by
  rw [infiniteSupportPerm_def]
  split_ifs <;> omega

@[simp, grind =]
theorem infiniteSupportPerm_symm_zero : infiniteSupportPerm.symm 0 = 1 := rfl

@[simp, grind =]
theorem infiniteSupportPerm_symm_two_mul_add_two (k : ℕ) :
    infiniteSupportPerm.symm (2 * k + 2) = 2 * k :=
  infiniteSupportPerm.symm_apply_eq.mpr (infiniteSupportPerm_two_mul k).symm

@[simp, grind =]
theorem infiniteSupportPerm_symm_two_mul_add_one (k : ℕ) :
    infiniteSupportPerm.symm (2 * k + 1) = 2 * k + 3 :=
  infiniteSupportPerm.symm_apply_eq.mpr (infiniteSupportPerm_two_mul_add_three k).symm

/-- `Equiv.Perm.infiniteSupportPerm` has no fixed points in `ℕ`. -/
theorem infiniteSupportPerm_ne_self (n : ℕ) : infiniteSupportPerm n ≠ n := by
  rw [infiniteSupportPerm_def]
  split_ifs <;> omega

@[simp, grind =]
theorem support_infiniteSupportPerm :
    { n : ℕ | infiniteSupportPerm n ≠ n } = _root_.Set.univ :=
  _root_.Set.eq_univ_of_forall infiniteSupportPerm_ne_self

/-- The support `{ n : ℕ | infiniteSupportPerm n ≠ n }` of `Equiv.Perm.infiniteSupportPerm` is
infinite. -/
theorem infinite_support_infiniteSupportPerm :
    { n : ℕ | infiniteSupportPerm n ≠ n }.Infinite := by
  rw [support_infiniteSupportPerm]
  exact _root_.Set.infinite_univ

end PointwiseTopology

/-! ### Subset Dominance, Infinite Bruhat Order, Tableaux, and Region Counts -/

section BruhatOrder

/-- Dominance relation on `n`-element subsets of `ℕ`: `X ≤ Y` holds when each `i`-th element of
`X` in increasing order is less than or equal to the `i`-th element of `Y` in increasing order. -/
def FinsetCardLE {n : ℕ} (X Y : { s : Finset ℕ // s.card = n }) : Prop :=
  ∀ i : Fin n, X.1.orderEmbOfFin X.2 i ≤ Y.1.orderEmbOfFin Y.2 i

/-- Definitional unfolding of `Equiv.Perm.FinsetCardLE`. -/
theorem finsetCardLE_def {n : ℕ} (X Y : { s : Finset ℕ // s.card = n }) :
    FinsetCardLE X Y ↔ ∀ i : Fin n, X.1.orderEmbOfFin X.2 i ≤ Y.1.orderEmbOfFin Y.2 i :=
  Iff.rfl

@[simp]
theorem finsetCardLE_refl {n : ℕ} (X : { s : Finset ℕ // s.card = n }) : FinsetCardLE X X :=
  fun _ ↦ le_rfl

/-- Transitivity of `Equiv.Perm.FinsetCardLE`. -/
theorem finsetCardLE_trans {n : ℕ} {X Y Z : { s : Finset ℕ // s.card = n }}
    (hXY : FinsetCardLE X Y) (hYZ : FinsetCardLE Y Z) : FinsetCardLE X Z :=
  fun i ↦ (hXY i).trans (hYZ i)

/-- Antisymmetry of `Equiv.Perm.FinsetCardLE`. -/
theorem finsetCardLE_antisymm {n : ℕ} {X Y : { s : Finset ℕ // s.card = n }}
    (hXY : FinsetCardLE X Y) (hYX : FinsetCardLE Y X) : X = Y := by
  have hemb : ⇑(X.1.orderEmbOfFin X.2) = ⇑(Y.1.orderEmbOfFin Y.2) :=
    funext fun i ↦ le_antisymm (hXY i) (hYX i)
  have hcoe : (X.1 : _root_.Set ℕ) = (Y.1 : _root_.Set ℕ) := by
    rw [← Finset.range_orderEmbOfFin X.1 X.2, ← Finset.range_orderEmbOfFin Y.1 Y.2, hemb]
  exact Subtype.ext (Finset.coe_inj.mp hcoe)

/-- The dominance `PartialOrder` on `{ s : Finset ℕ // s.card = n }` given by
`Equiv.Perm.FinsetCardLE`. -/
@[instance_reducible]
def finsetCardPartialOrder (n : ℕ) : PartialOrder { s : Finset ℕ // s.card = n } where
  le := FinsetCardLE
  lt X Y := FinsetCardLE X Y ∧ ¬ FinsetCardLE Y X
  le_refl := finsetCardLE_refl
  le_trans _ _ _ := finsetCardLE_trans
  le_antisymm _ _ := finsetCardLE_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl

@[simp]
theorem finsetCardPartialOrder_le (n : ℕ) :
    (finsetCardPartialOrder n).le = FinsetCardLE := rfl

/-- Weak infinite Bruhat order on `Equiv.Perm ℕ`: `BruhatLE τ σ` holds when for every `n : ℕ`,
the `n`-element prefix image `(Finset.range n).image τ` is dominated under `FinsetCardLE` by
`(Finset.range n).image σ`. -/
def BruhatLE (τ σ : Equiv.Perm ℕ) : Prop :=
  ∀ n : ℕ,
    FinsetCardLE
      ⟨(Finset.range n).image τ,
        (Finset.card_image_of_injective _ τ.injective).trans (Finset.card_range n)⟩
      ⟨(Finset.range n).image σ,
        (Finset.card_image_of_injective _ σ.injective).trans (Finset.card_range n)⟩

/-- Definitional unfolding of `Equiv.Perm.BruhatLE`. -/
theorem bruhatLE_def (τ σ : Equiv.Perm ℕ) :
    BruhatLE τ σ ↔
      ∀ n : ℕ,
        FinsetCardLE
          ⟨(Finset.range n).image τ,
            (Finset.card_image_of_injective _ τ.injective).trans (Finset.card_range n)⟩
          ⟨(Finset.range n).image σ,
            (Finset.card_image_of_injective _ σ.injective).trans (Finset.card_range n)⟩ :=
  Iff.rfl

/-- Strict infinite Bruhat order on `Equiv.Perm ℕ`: `BruhatLT τ σ` holds when `BruhatLE τ σ` and
`τ ≠ σ`. -/
def BruhatLT (τ σ : Equiv.Perm ℕ) : Prop :=
  BruhatLE τ σ ∧ τ ≠ σ

/-- Definitional unfolding of `Equiv.Perm.BruhatLT`. -/
theorem bruhatLT_def (τ σ : Equiv.Perm ℕ) : BruhatLT τ σ ↔ BruhatLE τ σ ∧ τ ≠ σ :=
  Iff.rfl

@[grind =]
theorem bruhatLT_iff (τ σ : Equiv.Perm ℕ) : BruhatLT τ σ ↔ BruhatLE τ σ ∧ τ ≠ σ :=
  Iff.rfl

@[simp]
theorem bruhatLE_refl (σ : Equiv.Perm ℕ) : BruhatLE σ σ :=
  fun _ _ ↦ le_rfl

@[simp]
theorem not_bruhatLT_self (σ : Equiv.Perm ℕ) : ¬ BruhatLT σ σ :=
  fun h ↦ h.2 rfl

/-- Transitivity of `Equiv.Perm.BruhatLE`. -/
theorem bruhatLE_trans {ρ τ σ : Equiv.Perm ℕ} (hρτ : BruhatLE ρ τ) (hτσ : BruhatLE τ σ) :
    BruhatLE ρ σ :=
  fun n ↦ finsetCardLE_trans (hρτ n) (hτσ n)

private lemma apply_eq_of_image_range_eq {τ σ : Equiv.Perm ℕ} {m : ℕ}
    (h1 : (Finset.range m).image τ = (Finset.range m).image σ)
    (h2 : (Finset.range (m + 1)).image τ = (Finset.range (m + 1)).image σ) :
    τ m = σ m := by
  have hmem : τ m ∈ (Finset.range (m + 1)).image σ := by
    rw [← h2]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩
  obtain ⟨k, hk, hkm⟩ := Finset.mem_image.mp hmem
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hk) with hlt | rfl
  · have hmem' : τ m ∈ (Finset.range m).image τ := by
      rw [h1]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, hkm⟩
    obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hmem'
    exact absurd (τ.injective hjm) (Finset.mem_range.mp hj).ne
  · exact hkm.symm

/-- Antisymmetry of `Equiv.Perm.BruhatLE`. -/
theorem bruhatLE_antisymm {τ σ : Equiv.Perm ℕ} (hτσ : BruhatLE τ σ) (hστ : BruhatLE σ τ) :
    τ = σ := by
  have himg : ∀ n : ℕ, (Finset.range n).image τ = (Finset.range n).image σ := fun n ↦
    congrArg Subtype.val (finsetCardLE_antisymm (hτσ n) (hστ n))
  exact Equiv.ext fun m ↦ apply_eq_of_image_range_eq (himg m) (himg (m + 1))

/-- `Equiv.Perm.BruhatLT` implies `Equiv.Perm.BruhatLE`. -/
theorem BruhatLT.bruhatLE {τ σ : Equiv.Perm ℕ} (h : BruhatLT τ σ) : BruhatLE τ σ := h.1

/-- `Equiv.Perm.BruhatLT` implies `≠`. -/
theorem BruhatLT.ne {τ σ : Equiv.Perm ℕ} (h : BruhatLT τ σ) : τ ≠ σ := h.2

/-- Strict-weak transitivity for `Equiv.Perm.BruhatLT` and `Equiv.Perm.BruhatLE`. -/
theorem BruhatLT.trans_le {ρ τ σ : Equiv.Perm ℕ} (hρτ : BruhatLT ρ τ) (hτσ : BruhatLE τ σ) :
    BruhatLT ρ σ :=
  ⟨bruhatLE_trans hρτ.1 hτσ, fun h ↦ hρτ.2 (bruhatLE_antisymm hρτ.1 (h ▸ hτσ))⟩

/-- Weak-strict transitivity for `Equiv.Perm.BruhatLE` and `Equiv.Perm.BruhatLT`. -/
theorem BruhatLE.trans_lt {ρ τ σ : Equiv.Perm ℕ} (hρτ : BruhatLE ρ τ) (hτσ : BruhatLT τ σ) :
    BruhatLT ρ σ :=
  ⟨bruhatLE_trans hρτ hτσ.1, fun h ↦ hτσ.2 (bruhatLE_antisymm hτσ.1 (h ▸ hρτ))⟩

/-- Transitivity of `Equiv.Perm.BruhatLT`. -/
theorem BruhatLT.trans {ρ τ σ : Equiv.Perm ℕ} (hρτ : BruhatLT ρ τ) (hτσ : BruhatLT τ σ) :
    BruhatLT ρ σ := hρτ.trans_le hτσ.1

/-- The infinite Bruhat `PartialOrder` on `Equiv.Perm ℕ`. -/
@[instance_reducible]
def bruhatPartialOrder : PartialOrder (Equiv.Perm ℕ) where
  le := BruhatLE
  lt := BruhatLT
  le_refl := bruhatLE_refl
  le_trans _ _ _ := bruhatLE_trans
  le_antisymm _ _ := bruhatLE_antisymm
  lt_iff_le_not_ge τ σ :=
    ⟨fun h ↦ ⟨h.1, fun hge : BruhatLE σ τ ↦ h.2 (bruhatLE_antisymm h.1 hge)⟩,
      fun h ↦ ⟨h.1, fun heq : τ = σ ↦ h.2 (heq ▸ bruhatLE_refl τ)⟩⟩

@[simp, grind =]
theorem bruhatPartialOrder_le : bruhatPartialOrder.le = BruhatLE := rfl

@[simp, grind =]
theorem bruhatPartialOrder_lt : bruhatPartialOrder.lt = BruhatLT := rfl

private lemma val_le_strictMono_fin {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∀ i : Fin n, (i : ℕ) ≤ f i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_lt hk
    have hlt : f ⟨m, hm⟩ < f ⟨m + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    exact Nat.succ_le_of_lt ((ih hm).trans_lt hlt)

private lemma orderEmbOfFin_range_apply {n : ℕ} (h : (Finset.range n).card = n) (i : Fin n) :
    (Finset.range n).orderEmbOfFin h i = (i : ℕ) := by
  have heq :=
    Finset.orderEmbOfFin_unique h (f := fun j : Fin n ↦ (j : ℕ))
      (fun j ↦ Finset.mem_range.mpr j.2) Fin.val_strictMono
  exact (congrFun heq i).symm

private lemma orderEmbOfFin_eq_of_eq {n : ℕ} {s t : Finset ℕ} (hst : s = t) (hs : s.card = n)
    (ht : t.card = n) (i : Fin n) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst hst
  rfl

/-- The identity permutation `1 : Equiv.Perm ℕ` is the minimum element of `Equiv.Perm.BruhatLE`. -/
@[simp]
theorem one_bruhatLE (σ : Equiv.Perm ℕ) : BruhatLE 1 σ := by
  intro n i
  have himg : (Finset.range n).image (⇑(1 : Equiv.Perm ℕ)) = Finset.range n := by simp
  rw [orderEmbOfFin_eq_of_eq himg _ (Finset.card_range n) i, orderEmbOfFin_range_apply]
  exact val_le_strictMono_fin (((Finset.range n).image σ).orderEmbOfFin _).strictMono i

@[simp, grind =]
theorem bruhatLE_one_iff {σ : Equiv.Perm ℕ} : BruhatLE σ 1 ↔ σ = 1 :=
  ⟨fun h ↦ bruhatLE_antisymm h (one_bruhatLE σ), fun h ↦ h ▸ bruhatLE_refl 1⟩

@[grind =]
theorem one_bruhatLT_iff_ne_one {σ : Equiv.Perm ℕ} : BruhatLT 1 σ ↔ σ ≠ 1 :=
  ⟨fun h ↦ h.2.symm, fun h ↦ ⟨one_bruhatLE σ, h.symm⟩⟩

/-- Entry `(q, k)` of the infinite staircase tableau attached to `σ : Equiv.Perm ℕ`: the `k`-th
element in increasing order of `(Finset.Iic q).image σ = {σ 0, …, σ q}`. -/
def tableauEntry (σ : Equiv.Perm ℕ) (q : ℕ) (k : Fin (q + 1)) : ℕ :=
  ((Finset.Iic q).image σ).orderEmbOfFin
    ((Finset.card_image_of_injective _ σ.injective).trans (Nat.card_Iic q)) k

/-- Definitional unfolding of `Equiv.Perm.tableauEntry`. -/
theorem tableauEntry_def (σ : Equiv.Perm ℕ) (q : ℕ) (k : Fin (q + 1)) :
    tableauEntry σ q k =
      ((Finset.Iic q).image σ).orderEmbOfFin
        ((Finset.card_image_of_injective _ σ.injective).trans (Nat.card_Iic q)) k :=
  rfl

/-- Each row `q` of the staircase tableau of `σ` is strictly increasing. -/
theorem tableauEntry_strictMono (σ : Equiv.Perm ℕ) (q : ℕ) : StrictMono (tableauEntry σ q) :=
  (((Finset.Iic q).image σ).orderEmbOfFin _).strictMono

/-- Every entry in row `q` of the tableau of `σ` belongs to `(Finset.Iic q).image σ`. -/
theorem tableauEntry_mem_image_Iic (σ : Equiv.Perm ℕ) (q : ℕ) (k : Fin (q + 1)) :
    tableauEntry σ q k ∈ (Finset.Iic q).image σ :=
  Finset.orderEmbOfFin_mem _ _ k

@[simp, grind =]
theorem tableauEntry_zero (σ : Equiv.Perm ℕ) (k : Fin 1) : tableauEntry σ 0 k = σ 0 := by
  have hIic : (Finset.Iic 0).image σ = {σ 0} := by ext x; simp [eq_comm]
  rw [tableauEntry_def, orderEmbOfFin_eq_of_eq hIic _ (Finset.card_singleton (σ 0)) k,
    Finset.orderEmbOfFin_singleton]

@[simp, grind =]
theorem tableauEntry_one (q : ℕ) (k : Fin (q + 1)) : tableauEntry 1 q k = k := by
  have himg : (Finset.Iic q).image (⇑(1 : Equiv.Perm ℕ)) = Finset.range (q + 1) := by
    rw [← Nat.range_succ_eq_Iic]; simp
  rw [tableauEntry_def, orderEmbOfFin_eq_of_eq himg _ (Finset.card_range (q + 1)) k,
    orderEmbOfFin_range_apply]

/-- Tableau criterion for the infinite Bruhat order: `BruhatLE τ σ` holds if and only if every
box `(q, k)` of the tableau of `τ` is less than or equal to box `(q, k)` of the tableau of `σ`. -/
theorem bruhatLE_iff_tableauEntry {τ σ : Equiv.Perm ℕ} :
    BruhatLE τ σ ↔ ∀ (q : ℕ) (k : Fin (q + 1)), tableauEntry τ q k ≤ tableauEntry σ q k := by
  have hstep : ∀ (π : Equiv.Perm ℕ) (q : ℕ) (k : Fin (q + 1)),
      ((Finset.range (q + 1)).image π).orderEmbOfFin
        ((Finset.card_image_of_injective _ π.injective).trans (Finset.card_range (q + 1))) k =
        tableauEntry π q k := fun π q k ↦ by
    rw [tableauEntry_def]; exact orderEmbOfFin_eq_of_eq (by rw [Nat.range_succ_eq_Iic]) _ _ k
  refine ⟨fun h q k ↦ by simpa only [hstep] using h (q + 1) k, fun h n ↦ ?_⟩
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ q => exact fun k ↦ by simpa only [hstep] using h q k

/-- Number of `1`-entries of the permutation matrix of `σ` inside the submatrix with row set
`X : Set ℕ` and finite column set `Y : Finset ℕ`, i.e., `|{ n ∈ Y | σ n ∈ X }|`. -/
noncomputable def permSubmatrixCount (σ : Equiv.Perm ℕ) (X : _root_.Set ℕ) (Y : Finset ℕ) : ℕ :=
  (@Finset.filter ℕ (fun n ↦ σ n ∈ X) (Classical.decPred _) Y).card

/-- Definitional unfolding of `Equiv.Perm.permSubmatrixCount`. -/
theorem permSubmatrixCount_def (σ : Equiv.Perm ℕ) (X : _root_.Set ℕ) (Y : Finset ℕ) :
    permSubmatrixCount σ X Y =
      (@Finset.filter ℕ (fun n ↦ σ n ∈ X) (Classical.decPred _) Y).card := rfl

/-- Evaluation of `Equiv.Perm.permSubmatrixCount` with any decidable membership instance on `X`. -/
theorem permSubmatrixCount_eq_card_filter (σ : Equiv.Perm ℕ) (X : _root_.Set ℕ)
    [DecidablePred (· ∈ X)] (Y : Finset ℕ) :
    permSubmatrixCount σ X Y = (Y.filter (fun n ↦ σ n ∈ X)).card := by
  rw [permSubmatrixCount_def]; congr 2

@[simp, grind =]
theorem permSubmatrixCount_empty_left (σ : Equiv.Perm ℕ) (Y : Finset ℕ) :
    permSubmatrixCount σ ∅ Y = 0 := by rw [permSubmatrixCount_eq_card_filter]; simp

@[simp, grind =]
theorem permSubmatrixCount_empty_right (σ : Equiv.Perm ℕ) (X : _root_.Set ℕ) :
    permSubmatrixCount σ X ∅ = 0 := by classical rw [permSubmatrixCount_eq_card_filter]; simp

/-- Row-disjoint additivity of `Equiv.Perm.permSubmatrixCount`. -/
theorem permSubmatrixCount_union_left (σ : Equiv.Perm ℕ) {X₁ X₂ : _root_.Set ℕ}
    (hX : Disjoint X₁ X₂) (Y : Finset ℕ) :
    permSubmatrixCount σ (X₁ ∪ X₂) Y =
      permSubmatrixCount σ X₁ Y + permSubmatrixCount σ X₂ Y := by
  classical
  simp only [permSubmatrixCount_eq_card_filter]
  have hunion :
      Y.filter (fun n ↦ σ n ∈ X₁ ∪ X₂) =
        Y.filter (fun n ↦ σ n ∈ X₁) ∪ Y.filter (fun n ↦ σ n ∈ X₂) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, _root_.Set.mem_union, and_or_left]
  have hdisj : Disjoint (Y.filter (fun n ↦ σ n ∈ X₁)) (Y.filter (fun n ↦ σ n ∈ X₂)) := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hX.le_bot ⟨(Finset.mem_filter.mp hn₁).2, (Finset.mem_filter.mp hn₂).2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Column-disjoint additivity of `Equiv.Perm.permSubmatrixCount`. -/
theorem permSubmatrixCount_union_right (σ : Equiv.Perm ℕ) (X : _root_.Set ℕ) {Y₁ Y₂ : Finset ℕ}
    (hY : Disjoint Y₁ Y₂) :
    permSubmatrixCount σ X (Y₁ ∪ Y₂) =
      permSubmatrixCount σ X Y₁ + permSubmatrixCount σ X Y₂ := by
  classical
  simp only [permSubmatrixCount_eq_card_filter, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hY)

/-- Upper-left region count `r_{p, q}(σ) = |{ n ≤ q | σ n ≤ p }|` of a permutation `σ`. -/
def bruhatUpperLeftCount (σ : Equiv.Perm ℕ) (p q : ℕ) : ℕ :=
  ((Finset.Iic q).filter (fun n ↦ σ n ≤ p)).card

/-- Definitional unfolding of `Equiv.Perm.bruhatUpperLeftCount`. -/
theorem bruhatUpperLeftCount_def (σ : Equiv.Perm ℕ) (p q : ℕ) :
    bruhatUpperLeftCount σ p q = ((Finset.Iic q).filter (fun n ↦ σ n ≤ p)).card :=
  rfl

/-- Lower-left region count `r_{≥ p, q}(σ) = |{ n ≤ q | p ≤ σ n }|` of a permutation `σ`. -/
def bruhatLowerLeftCount (σ : Equiv.Perm ℕ) (p q : ℕ) : ℕ :=
  ((Finset.Iic q).filter (fun n ↦ p ≤ σ n)).card

/-- Definitional unfolding of `Equiv.Perm.bruhatLowerLeftCount`. -/
theorem bruhatLowerLeftCount_def (σ : Equiv.Perm ℕ) (p q : ℕ) :
    bruhatLowerLeftCount σ p q = ((Finset.Iic q).filter (fun n ↦ p ≤ σ n)).card :=
  rfl

@[simp, grind =]
theorem permSubmatrixCount_Iic (σ : Equiv.Perm ℕ) (p q : ℕ) :
    permSubmatrixCount σ (_root_.Set.Iic p) (Finset.Iic q) = bruhatUpperLeftCount σ p q := by
  rw [permSubmatrixCount_eq_card_filter, bruhatUpperLeftCount_def]
  rfl

@[simp, grind =]
theorem permSubmatrixCount_Ici (σ : Equiv.Perm ℕ) (p q : ℕ) :
    permSubmatrixCount σ (_root_.Set.Ici p) (Finset.Iic q) = bruhatLowerLeftCount σ p q := by
  rw [permSubmatrixCount_eq_card_filter, bruhatLowerLeftCount_def]
  rfl

@[simp, grind =]
theorem bruhatLowerLeftCount_zero (σ : Equiv.Perm ℕ) (q : ℕ) :
    bruhatLowerLeftCount σ 0 q = q + 1 := by
  rw [bruhatLowerLeftCount_def]
  simp [Nat.card_Iic]

/-- Complementary column-sum identity `r_{≥ p + 1, q}(σ) + r_{p, q}(σ) = q + 1`. -/
theorem bruhatLowerLeftCount_succ_add (σ : Equiv.Perm ℕ) (p q : ℕ) :
    bruhatLowerLeftCount σ (p + 1) q + bruhatUpperLeftCount σ p q = q + 1 := by
  rw [bruhatLowerLeftCount_def, bruhatUpperLeftCount_def, add_comm]
  have hneg :
      (Finset.Iic q).filter (fun n ↦ p + 1 ≤ σ n) =
        (Finset.Iic q).filter (fun n ↦ ¬ σ n ≤ p) := by
    congr 1
    funext n
    simp only [not_le]
    rfl
  rw [hneg, Finset.card_filter_add_card_filter_not, Nat.card_Iic]

private lemma bruhatUpperLeftCount_eq_card_tableauEntry_le (σ : Equiv.Perm ℕ) (i j : ℕ) :
    bruhatUpperLeftCount σ i j =
      (Finset.univ.filter (fun k : Fin (j + 1) ↦ tableauEntry σ j k ≤ i)).card := by
  rw [bruhatUpperLeftCount_def]
  let S : Finset ℕ := (Finset.Iic j).image σ
  have hS : S.card = j + 1 :=
    (Finset.card_image_of_injective _ σ.injective).trans (Nat.card_Iic j)
  let e : Fin (j + 1) ↪o ℕ := S.orderEmbOfFin hS
  have himg1 :
      ((Finset.Iic j).filter (fun n ↦ σ n ≤ i)).image σ = S.filter (fun x ↦ x ≤ i) := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨fun ⟨n, ⟨hn, hle⟩, hnx⟩ ↦ ⟨⟨n, hn, hnx⟩, hnx ▸ hle⟩,
      fun ⟨⟨n, hn, hnx⟩, hle⟩ ↦ ⟨n, ⟨hn, hnx.symm ▸ hle⟩, hnx⟩⟩
  have himg2 :
      (Finset.univ.filter (fun k : Fin (j + 1) ↦ e k ≤ i)).image e =
        S.filter (fun x ↦ x ≤ i) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hle, hkx⟩ ↦ ⟨hkx ▸ Finset.orderEmbOfFin_mem S hS k, hkx ▸ hle⟩, ?_⟩
    rintro ⟨hxS, hle⟩
    have hxrange : x ∈ _root_.Set.range e := by
      rw [Finset.range_orderEmbOfFin S hS]
      exact hxS
    obtain ⟨k, rfl⟩ := hxrange
    exact ⟨k, hle, rfl⟩
  rw [← Finset.card_image_of_injective _ σ.injective, himg1, ← himg2,
    Finset.card_image_of_injective _ e.injective]
  rfl

/-- Upper-left region criterion for the infinite Bruhat order: `BruhatLE σ τ` holds if and only if
`bruhatUpperLeftCount τ i j ≤ bruhatUpperLeftCount σ i j` for all `i, j : ℕ`. -/
theorem bruhatLE_iff_upperLeftCount {σ τ : Equiv.Perm ℕ} :
    BruhatLE σ τ ↔ ∀ i j : ℕ, bruhatUpperLeftCount τ i j ≤ bruhatUpperLeftCount σ i j := by
  rw [bruhatLE_iff_tableauEntry]
  constructor
  · intro h i j
    rw [bruhatUpperLeftCount_eq_card_tableauEntry_le,
      bruhatUpperLeftCount_eq_card_tableauEntry_le]
    exact Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (h j k).trans hk
  · intro h j k
    by_contra! hlt
    have hcount := h (tableauEntry τ j k) j
    rw [bruhatUpperLeftCount_eq_card_tableauEntry_le,
      bruhatUpperLeftCount_eq_card_tableauEntry_le] at hcount
    set b := tableauEntry τ j k
    have hlow :
        k.1 + 1 ≤
          (Finset.univ.filter (fun r : Fin (j + 1) ↦ tableauEntry τ j r ≤ b)).card := by
      have hsub :
          Finset.Iic k ⊆
            Finset.univ.filter (fun r : Fin (j + 1) ↦ tableauEntry τ j r ≤ b) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (tableauEntry_strictMono τ j).monotone (Finset.mem_Iic.mp hr)
      simpa only [Fin.card_Iic] using Finset.card_le_card hsub
    have hhigh :
        (Finset.univ.filter (fun r : Fin (j + 1) ↦ tableauEntry σ j r ≤ b)).card ≤ k.1 := by
      have hsub :
          Finset.univ.filter (fun r : Fin (j + 1) ↦ tableauEntry σ j r ≤ b) ⊆ Finset.Iio k := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [Finset.mem_Iio]
        by_contra! hkr
        have hkle : tableauEntry σ j k ≤ tableauEntry σ j r :=
          (tableauEntry_strictMono σ j).monotone hkr
        exact (hlt.trans_le (hkle.trans hr)).false
      simpa only [Fin.card_Iio] using Finset.card_le_card hsub
    omega

/-- Lower-left region criterion for the infinite Bruhat order: `BruhatLE τ σ` holds if and only if
`bruhatLowerLeftCount τ p q ≤ bruhatLowerLeftCount σ p q` for all `p, q : ℕ`. -/
theorem bruhatLE_iff_lowerLeftCount {τ σ : Equiv.Perm ℕ} :
    BruhatLE τ σ ↔ ∀ p q : ℕ, bruhatLowerLeftCount τ p q ≤ bruhatLowerLeftCount σ p q := by
  rw [bruhatLE_iff_upperLeftCount]
  constructor
  · intro h p q
    cases p with
    | zero => simp
    | succ i =>
      have hτ := bruhatLowerLeftCount_succ_add τ i q
      have hσ := bruhatLowerLeftCount_succ_add σ i q
      have hi := h i q
      omega
  · intro h i j
    have hτ := bruhatLowerLeftCount_succ_add τ i j
    have hσ := bruhatLowerLeftCount_succ_add σ i j
    have hi := h (i + 1) j
    omega

end BruhatOrder

/-! ### First Differing Index, Transpositions, and Infinite Descending Chains -/

section TranspositionsAndChains

/-- Support identity `Supp(σ⁻¹ τ) = { n : ℕ | σ n ≠ τ n }`. -/
theorem support_inv_mul_eq (σ τ : Equiv.Perm ℕ) :
    { n : ℕ | (σ⁻¹ * τ) n ≠ n } = { n : ℕ | σ n ≠ τ n } := by
  ext n
  simp only [_root_.Set.mem_ofPred_eq, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ne_eq]
  exact not_congr (σ.symm_apply_eq.trans eq_comm)

/-- Distinct permutations of `ℕ` differ at some natural number. -/
theorem exists_apply_ne_of_ne {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) : ∃ n : ℕ, σ n ≠ τ n := by
  by_contra! h'
  exact h (Equiv.ext h')

/-- The first differing index `d(σ, τ)` of two distinct permutations `σ, τ : Equiv.Perm ℕ`,
defined as the least `n : ℕ` with `σ n ≠ τ n` (equivalently `min Supp(σ⁻¹ τ)`). -/
def firstDiff {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) : ℕ :=
  Nat.find (exists_apply_ne_of_ne h)

/-- `Equiv.Perm.firstDiff h` is the least element of `Supp(σ⁻¹ τ) = { n : ℕ | (σ⁻¹ * τ) n ≠ n }`. -/
theorem isLeast_support_inv_mul_firstDiff {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) :
    IsLeast { n : ℕ | (σ⁻¹ * τ) n ≠ n } (firstDiff h) := by
  rw [support_inv_mul_eq]
  exact ⟨Nat.find_spec (exists_apply_ne_of_ne h),
    fun m hm ↦ Nat.find_min' (exists_apply_ne_of_ne h) hm⟩

/-- Definitional / infimum characterization of `Equiv.Perm.firstDiff` on `Supp(σ⁻¹ τ)`. -/
theorem firstDiff_def {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) :
    firstDiff h = sInf { n : ℕ | (σ⁻¹ * τ) n ≠ n } :=
  (isLeast_support_inv_mul_firstDiff h).csInf_eq.symm

@[simp]
theorem firstDiff_spec {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) :
    σ (firstDiff h) ≠ τ (firstDiff h) :=
  Nat.find_spec (exists_apply_ne_of_ne h)

/-- Every index strictly below `Equiv.Perm.firstDiff h` takes equal values under `σ` and `τ`. -/
theorem apply_eq_of_lt_firstDiff {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) :
    ∀ m < firstDiff h, σ m = τ m := by
  intro m hm
  by_contra hne
  exact (Nat.find_min (exists_apply_ne_of_ne h) hm) hne

/-- Any differing index bounds `Equiv.Perm.firstDiff h` from above. -/
theorem firstDiff_le_of_ne {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) {m : ℕ} (hm : σ m ≠ τ m) :
    firstDiff h ≤ m :=
  Nat.find_min' (exists_apply_ne_of_ne h) hm

@[simp]
theorem firstDiff_eq_iff {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) {p : ℕ} :
    firstDiff h = p ↔ σ p ≠ τ p ∧ ∀ m < p, σ m = τ m := by
  constructor
  · rintro rfl
    exact ⟨firstDiff_spec h, apply_eq_of_lt_firstDiff h⟩
  · rintro ⟨hne, hlt⟩
    refine le_antisymm (firstDiff_le_of_ne h hne) ?_
    by_contra! hp
    exact firstDiff_spec h (hlt _ hp)

theorem lt_firstDiff_iff {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) {p : ℕ} :
    p < firstDiff h ↔ ∀ m ≤ p, σ m = τ m := by
  constructor
  · intro hp m hm
    exact apply_eq_of_lt_firstDiff h m (hm.trans_lt hp)
  · intro hp
    by_contra! hle
    exact firstDiff_spec h (hp _ hle)

@[grind =]
theorem firstDiff_comm {σ τ : Equiv.Perm ℕ} (h : σ ≠ τ) :
    firstDiff h.symm = firstDiff h := by
  rw [firstDiff_eq_iff]
  exact ⟨(firstDiff_spec h).symm, fun m hm ↦ (apply_eq_of_lt_firstDiff h m hm).symm⟩

/-- If `σ < τ` in the infinite Bruhat order and `q = firstDiff h.2`, then `σ q < τ q`. -/
theorem apply_firstDiff_lt_of_bruhatLT {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    σ (firstDiff h.2) < τ (firstDiff h.2) := by
  set q := firstDiff h.2
  have hcount : bruhatUpperLeftCount τ (τ q) q ≤ bruhatUpperLeftCount σ (τ q) q :=
    (bruhatLE_iff_upperLeftCount.mp h.1) (τ q) q
  have hIic : Finset.Iic q = insert q (Finset.Iio q) := by
    ext m
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    omega
  have hpref :
      (Finset.Iio q).filter (fun m ↦ σ m ≤ τ q) =
        (Finset.Iio q).filter (fun m ↦ τ m ≤ τ q) := by
    refine Finset.filter_congr fun m hm ↦ ?_
    rw [apply_eq_of_lt_firstDiff h.2 m (Finset.mem_Iio.mp hm)]
  have hτq :
      bruhatUpperLeftCount τ (τ q) q =
        ((Finset.Iio q).filter (fun m ↦ τ m ≤ τ q)).card + 1 := by
    rw [bruhatUpperLeftCount_def, hIic, Finset.filter_insert]
    simp only [le_refl, ↓reduceIte]
    rw [Finset.card_insert_of_notMem]
    simp
  by_contra! hle
  have hlt : τ q < σ q := lt_of_le_of_ne hle (firstDiff_spec h.2).symm
  have hσq :
      bruhatUpperLeftCount σ (τ q) q =
        ((Finset.Iio q).filter (fun m ↦ τ m ≤ τ q)).card := by
    rw [bruhatUpperLeftCount_def, hIic, Finset.filter_insert]
    split_ifs with hcond
    · exact absurd hcond (not_le_of_gt hlt)
    · exact congrArg Finset.card hpref
  omega

private lemma bruhatUpperLeftCount_mul_swap {τ : Equiv.Perm ℕ} {p q : ℕ} (hpq : p < q)
    (hτ : τ q < τ p) (i j : ℕ) :
    bruhatUpperLeftCount (τ * Equiv.swap p q) i j =
      if τ q ≤ i ∧ i < τ p ∧ p ≤ j ∧ j < q then bruhatUpperLeftCount τ i j + 1
      else bruhatUpperLeftCount τ i j := by
  let ρ : Equiv.Perm ℕ := τ * Equiv.swap p q
  change bruhatUpperLeftCount ρ i j = _
  by_cases hjp : j < p
  · have hno : ¬ (τ q ≤ i ∧ i < τ p ∧ p ≤ j ∧ j < q) := by omega
    simp only [hno, ite_false, bruhatUpperLeftCount_def]
    congr 1
    refine Finset.filter_congr fun n hn ↦ ?_
    have hnj : n ≤ j := Finset.mem_Iic.mp hn
    have hnp : n ≠ p := by omega
    have hnq : n ≠ q := by omega
    simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnp hnq]
  by_cases hqj : q ≤ j
  · have hno : ¬ (τ q ≤ i ∧ i < τ p ∧ p ≤ j ∧ j < q) := by omega
    simp only [hno, ite_false, bruhatUpperLeftCount_def]
    have hsw : ∀ k ≤ j, Equiv.swap p q k ≤ j := fun k hk ↦ by
      by_cases hkp : k = p
      · subst hkp; simpa using hqj
      by_cases hkq : k = q
      · subst hkq; simpa using hpq.le.trans hqj
      · simpa only [Equiv.swap_apply_of_ne_of_ne hkp hkq] using hk
    have himg :
        ((Finset.Iic j).filter (fun n ↦ ρ n ≤ i)).image (Equiv.swap p q) =
          (Finset.Iic j).filter (fun n ↦ τ n ≤ i) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨fun ⟨n, ⟨hn, hρn⟩, hnm⟩ ↦ ⟨hnm ▸ hsw n hn,
          by simpa only [← hnm, ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_self] using hρn⟩,
        fun ⟨hm, hτm⟩ ↦ ⟨Equiv.swap p q m, ⟨hsw m hm,
          by simpa only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_self] using hτm⟩,
          Equiv.swap_apply_self p q m⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (Equiv.swap p q).injective]
  have hpj : p ≤ j := Nat.not_lt.mp hjp
  have hjq : j < q := Nat.not_le.mp hqj
  have hdecomp : Finset.Iic j = insert p ((Finset.Iic j).erase p) :=
    (Finset.insert_erase (Finset.mem_Iic.mpr hpj)).symm
  have herase :
      ((Finset.Iic j).erase p).filter (fun n ↦ ρ n ≤ i) =
        ((Finset.Iic j).erase p).filter (fun n ↦ τ n ≤ i) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    have hnp : n ≠ p := (Finset.mem_erase.mp hn).1
    have hnq : n ≠ q := by
      have hnj : n ≤ j := Finset.mem_Iic.mp (Finset.mem_erase.mp hn).2
      omega
    simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnp hnq]
  have hρp : ρ p = τ q := by simp [ρ]
  have hp_not : p ∉ ((Finset.Iic j).erase p).filter (fun n ↦ τ n ≤ i) := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  rw [bruhatUpperLeftCount_def, bruhatUpperLeftCount_def, hdecomp,
    Finset.filter_insert, Finset.filter_insert, herase, hρp]
  by_cases hi1 : τ q ≤ i
  · by_cases hi2 : i < τ p
    · have hni : ¬ τ p ≤ i := not_le_of_gt hi2
      simp only [hi1, hi2, hpj, hjq, and_self, ↓reduceIte, hni,
        Finset.card_insert_of_notMem hp_not]
    · have hti : τ p ≤ i := Nat.not_lt.mp hi2
      simp only [hi1, hi2, hpj, hjq, and_true, and_false, ↓reduceIte, hti]
  · have hni : ¬ τ p ≤ i := by omega
    simp only [hi1, false_and, ↓reduceIte, hni]

/-- Right multiplication by a transposition `(p, q)` with `p < q` goes strictly down in the
infinite Bruhat order if and only if `τ q < τ p`. -/
@[grind =]
theorem bruhatLT_mul_swap_iff {τ : Equiv.Perm ℕ} {p q : ℕ} (hpq : p < q) :
    BruhatLT (τ * Equiv.swap p q) τ ↔ τ q < τ p := by
  constructor
  · intro h
    have hdiff : firstDiff h.2 = p := by
      rw [firstDiff_eq_iff]
      refine ⟨?_, fun m hm ↦ ?_⟩
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, ne_eq, τ.injective.eq_iff,
          hpq.ne', not_false_eq_true]
      · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hm.ne (hm.trans hpq).ne]
    have hlt := apply_firstDiff_lt_of_bruhatLT h
    rw [hdiff] at hlt
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hlt
  · intro hτ
    have hne : τ * Equiv.swap p q ≠ τ := by
      intro heq
      have hval := congrArg (fun π : Equiv.Perm ℕ ↦ π p) heq
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, τ.injective.eq_iff] at hval
      exact hpq.ne' hval
    refine ⟨bruhatLE_iff_upperLeftCount.mpr fun i j ↦ ?_, hne⟩
    rw [bruhatUpperLeftCount_mul_swap hpq hτ i j]
    split_ifs <;> omega

private lemma exists_gt_apply_between_of_bruhatLT {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    ∃ n : ℕ, firstDiff h.2 < n ∧ σ (firstDiff h.2) ≤ τ n ∧ τ n < τ (firstDiff h.2) := by
  set p := firstDiff h.2
  have hinv : τ (τ⁻¹ (σ p)) = σ p := τ.apply_symm_apply (σ p)
  refine ⟨τ⁻¹ (σ p), ?_, hinv.ge, hinv.trans_lt (apply_firstDiff_lt_of_bruhatLT h)⟩
  by_contra! hr
  rcases hr.eq_or_lt with heq | hlt
  · exact firstDiff_spec h.2 (hinv.symm.trans (congrArg τ heq))
  · have h1 : σ (τ⁻¹ (σ p)) = σ p := (apply_eq_of_lt_firstDiff h.2 _ hlt).trans hinv
    exact hlt.ne (σ.injective h1)

/-- Canonical minimal upper index `q > firstDiff h.2` used in a Bruhat-descending transposition
step from `τ` toward `σ`. -/
private def nextSwapUpper {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) : ℕ :=
  Nat.find (exists_gt_apply_between_of_bruhatLT h)

private lemma nextSwapUpper_props {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    let p := firstDiff h.2
    let q := nextSwapUpper h
    p < q ∧
      BruhatLE σ (τ * Equiv.swap p q) ∧
      BruhatLT (τ * Equiv.swap p q) τ ∧
      σ p ≤ (τ * Equiv.swap p q) p ∧
      (τ * Equiv.swap p q) p < τ p ∧
      ∀ m < p, (τ * Equiv.swap p q) m = τ m := by
  set p := firstDiff h.2
  set q := nextSwapUpper h
  obtain ⟨hpq, hσq, hqp⟩ := Nat.find_spec (exists_gt_apply_between_of_bruhatLT h)
  change p < q at hpq
  change σ p ≤ τ q at hσq
  change τ q < τ p at hqp
  have hmin : ∀ n : ℕ, p < n → n < q → ¬ (σ p ≤ τ n ∧ τ n < τ p) := fun n hpn hnq ⟨h1, h2⟩ ↦
    Nat.find_min (exists_gt_apply_between_of_bruhatLT h) hnq ⟨hpn, h1, h2⟩
  have hlt : BruhatLT (τ * Equiv.swap p q) τ := (bruhatLT_mul_swap_iff hpq).mpr hqp
  have hval : (τ * Equiv.swap p q) p = τ q := by simp
  have hfix : ∀ m < p, (τ * Equiv.swap p q) m = τ m := fun m hm ↦
    congrArg τ (Equiv.swap_apply_of_ne_of_ne hm.ne (hm.trans hpq).ne)
  refine ⟨hpq, bruhatLE_iff_upperLeftCount.mpr fun i j ↦ ?_, hlt, hval ▸ hσq, hval ▸ hqp, hfix⟩
  rw [bruhatUpperLeftCount_mul_swap hpq hqp i j]
  split_ifs with hbox
  · obtain ⟨hτqi, hiτp, hpj, hjq⟩ := hbox
    have hσpi : σ p ≤ i := hσq.trans hτqi
    have hXdisj : Disjoint (_root_.Set.Iio (σ p)) (_root_.Set.Icc (σ p) i) :=
      _root_.Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        (_root_.Set.mem_Iio.mp hx1).not_ge (_root_.Set.mem_Icc.mp hx2).1
    have hXunion : _root_.Set.Iio (σ p) ∪ _root_.Set.Icc (σ p) i = _root_.Set.Iic i := by
      ext x; simp only [_root_.Set.mem_union, _root_.Set.mem_Iio, _root_.Set.mem_Icc,
        _root_.Set.mem_Iic]; omega
    have hYdisj : Disjoint (Finset.Iio p) (Finset.Icc p j) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_Iio.mp hx1).not_ge (Finset.mem_Icc.mp hx2).1
    have hYunion : Finset.Iio p ∪ Finset.Icc p j = Finset.Iic j := by
      ext x; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc, Finset.mem_Iic]; omega
    have hsplit : ∀ π : Equiv.Perm ℕ,
        bruhatUpperLeftCount π i j =
          permSubmatrixCount π (_root_.Set.Iio (σ p)) (Finset.Iic j) +
            (permSubmatrixCount π (_root_.Set.Icc (σ p) i) (Finset.Iio p) +
              permSubmatrixCount π (_root_.Set.Icc (σ p) i) (Finset.Icc p j)) := fun π ↦ by
      rw [← permSubmatrixCount_Iic, ← hXunion, permSubmatrixCount_union_left π hXdisj,
        ← hYunion, permSubmatrixCount_union_right π (_root_.Set.Icc (σ p) i) hYdisj, hYunion]
    have ha :
        permSubmatrixCount τ (_root_.Set.Iio (σ p)) (Finset.Iic j) ≤
          permSubmatrixCount σ (_root_.Set.Iio (σ p)) (Finset.Iic j) := by
      rcases Nat.eq_zero_or_pos (σ p) with hzero | hpos
      · have hemp : _root_.Set.Iio (σ p) = ∅ := by simp [hzero]
        simp [hemp]
      · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hIio : _root_.Set.Iio (σ p) = _root_.Set.Iic s := by
          ext x; simp only [hs, _root_.Set.mem_Iio, _root_.Set.mem_Iic]; omega
        rw [hIio, permSubmatrixCount_Iic, permSubmatrixCount_Iic]
        exact (bruhatLE_iff_upperLeftCount.mp h.1) s j
    have hb :
        permSubmatrixCount τ (_root_.Set.Icc (σ p) i) (Finset.Iio p) =
          permSubmatrixCount σ (_root_.Set.Icc (σ p) i) (Finset.Iio p) := by
      classical
      rw [permSubmatrixCount_eq_card_filter, permSubmatrixCount_eq_card_filter]
      congr 1
      refine Finset.filter_congr fun m hm ↦ ?_
      rw [apply_eq_of_lt_firstDiff h.2 m (Finset.mem_Iio.mp hm)]
    have hc_τ : permSubmatrixCount τ (_root_.Set.Icc (σ p) i) (Finset.Icc p j) = 0 := by
      classical
      rw [permSubmatrixCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn ⟨h1, h2⟩
      obtain ⟨hpn, hnj⟩ := Finset.mem_Icc.mp hn
      rcases hpn.eq_or_lt with rfl | hp_lt_n
      · exact (h2.trans_lt hiτp).false
      · exact hmin n hp_lt_n (hnj.trans_lt hjq) ⟨h1, h2.trans_lt hiτp⟩
    have hc_σ : 1 ≤ permSubmatrixCount σ (_root_.Set.Icc (σ p) i) (Finset.Icc p j) := by
      classical
      rw [permSubmatrixCount_eq_card_filter, Finset.one_le_card]
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hpj⟩, le_rfl, hσpi⟩⟩
    rw [hsplit τ, hsplit σ, hb, hc_τ]
    omega
  · exact (bruhatLE_iff_upperLeftCount.mp h.1) i j

/-- If `σ < τ` in the infinite Bruhat order and `p = firstDiff h.2`, there exists `q > p` such
that right multiplication by `(p, q)` satisfies `σ ≤ τ * (p, q) < τ`,
`σ p ≤ (τ * (p, q)) p < τ p`, and `(τ * (p, q)) m = τ m` for all `m < p`. -/
theorem exists_gt_bruhatLE_mul_swap {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    ∃ q : ℕ,
      firstDiff h.2 < q ∧
      BruhatLE σ (τ * Equiv.swap (firstDiff h.2) q) ∧
      BruhatLT (τ * Equiv.swap (firstDiff h.2) q) τ ∧
      σ (firstDiff h.2) ≤ (τ * Equiv.swap (firstDiff h.2) q) (firstDiff h.2) ∧
      (τ * Equiv.swap (firstDiff h.2) q) (firstDiff h.2) < τ (firstDiff h.2) ∧
      ∀ m < firstDiff h.2, (τ * Equiv.swap (firstDiff h.2) q) m = τ m :=
  ⟨nextSwapUpper h, nextSwapUpper_props h⟩

/-- Finite sequence of right partial products `τ * (p 0, q 0) * ⋯ * (p (j - 1), q (j - 1))`
indexed by `j : Fin (n + 1)`. -/
def mulSwapFin (τ : Equiv.Perm ℕ) {n : ℕ} (p q : Fin n → ℕ) (j : Fin (n + 1)) : Equiv.Perm ℕ :=
  Fin.foldl j.1
    (fun acc (k : Fin j.1) ↦
      acc * Equiv.swap (p ⟨k.1, k.2.trans_le (Fin.is_le j)⟩)
        (q ⟨k.1, k.2.trans_le (Fin.is_le j)⟩))
    τ

/-- Definitional unfolding of `Equiv.Perm.mulSwapFin`. -/
theorem mulSwapFin_def (τ : Equiv.Perm ℕ) {n : ℕ} (p q : Fin n → ℕ) (j : Fin (n + 1)) :
    mulSwapFin τ p q j =
      Fin.foldl j.1
        (fun acc (k : Fin j.1) ↦
          acc * Equiv.swap (p ⟨k.1, k.2.trans_le (Fin.is_le j)⟩)
            (q ⟨k.1, k.2.trans_le (Fin.is_le j)⟩))
        τ :=
  rfl

@[simp, grind =]
theorem mulSwapFin_zero (τ : Equiv.Perm ℕ) {n : ℕ} (p q : Fin n → ℕ) :
    mulSwapFin τ p q 0 = τ := rfl

@[simp, grind =]
theorem mulSwapFin_succ (τ : Equiv.Perm ℕ) {n : ℕ} (p q : Fin n → ℕ) (i : Fin n) :
    mulSwapFin τ p q i.succ = mulSwapFin τ p q i.castSucc * Equiv.swap (p i) (q i) := by
  rw [mulSwapFin_def, mulSwapFin_def]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.foldl_succ_last, Fin.val_last]

/-- Infinite sequence of right partial products `τ_0 = τ`, `τ_{i + 1} = τ_i * (p i, q i)`. -/
def mulSwapSeq (τ : Equiv.Perm ℕ) (p q : ℕ → ℕ) : ℕ → Equiv.Perm ℕ
  | 0 => τ
  | i + 1 => mulSwapSeq τ p q i * Equiv.swap (p i) (q i)

/-- Definitional unfolding of `Equiv.Perm.mulSwapSeq`. -/
theorem mulSwapSeq_def (τ : Equiv.Perm ℕ) (p q : ℕ → ℕ) :
    mulSwapSeq τ p q 0 = τ ∧
      ∀ i : ℕ, mulSwapSeq τ p q (i + 1) = mulSwapSeq τ p q i * Equiv.swap (p i) (q i) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem mulSwapSeq_zero (τ : Equiv.Perm ℕ) (p q : ℕ → ℕ) : mulSwapSeq τ p q 0 = τ := rfl

@[simp, grind =]
theorem mulSwapSeq_succ (τ : Equiv.Perm ℕ) (p q : ℕ → ℕ) (i : ℕ) :
    mulSwapSeq τ p q (i + 1) = mulSwapSeq τ p q i * Equiv.swap (p i) (q i) := rfl

/-- Initial segments of `Equiv.Perm.mulSwapSeq` agree with `Equiv.Perm.mulSwapFin`. -/
theorem mulSwapFin_eq_mulSwapSeq (τ : Equiv.Perm ℕ) (p q : ℕ → ℕ) (n : ℕ) (j : Fin (n + 1)) :
    mulSwapFin τ (fun i : Fin n ↦ p i) (fun i : Fin n ↦ q i) j = mulSwapSeq τ p q j.1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [mulSwapFin_succ, ih, Fin.val_succ, Fin.val_castSucc, mulSwapSeq_succ]

private lemma exists_mulSwapFin_agree_at_firstDiff :
    ∀ (k : ℕ) {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ),
      τ (firstDiff h.2) - σ (firstDiff h.2) ≤ k →
      ∃ (n : ℕ) (p q : Fin n → ℕ),
        1 ≤ n ∧
        (∀ i : Fin n, p i < q i) ∧
        (∀ i : Fin n, BruhatLT (mulSwapFin τ p q i.succ) (mulSwapFin τ p q i.castSucc)) ∧
        BruhatLE σ (mulSwapFin τ p q (Fin.last n)) ∧
        ∀ m ≤ firstDiff h.2, mulSwapFin τ p q (Fin.last n) m = σ m
  | 0, σ, τ, h, hk => by
    have hlt := apply_firstDiff_lt_of_bruhatLT h
    omega
  | k + 1, σ, τ, h, hk => by
    set p₀ := firstDiff h.2
    obtain ⟨q₀, hpq₀, hle₁, hlt₁, hσ_le₁, h₁_lt_τ, hfix₁⟩ := exists_gt_bruhatLE_mul_swap h
    set τ₁ := τ * Equiv.swap p₀ q₀
    have hτ₁_lt : τ₁ p₀ < τ p₀ := h₁_lt_τ
    rcases hσ_le₁.eq_or_lt with heq₁ | hlt_σ₁
    · have hval1 :
          mulSwapFin τ (fun _ : Fin 1 ↦ p₀) (fun _ : Fin 1 ↦ q₀) (0 : Fin 1).succ = τ₁ := by
        rw [mulSwapFin_succ, Fin.castSucc_zero, mulSwapFin_zero]
      have hlast1 : Fin.last 1 = (0 : Fin 1).succ := rfl
      refine ⟨1, fun _ ↦ p₀, fun _ ↦ q₀, le_rfl, fun _ ↦ hpq₀, fun i ↦ ?_,
        hlast1.symm ▸ hval1.symm ▸ hle₁, fun m hm ↦ ?_⟩
      · rw [Subsingleton.elim i 0, hval1, Fin.castSucc_zero, mulSwapFin_zero]; exact hlt₁
      · rw [hlast1, hval1]
        rcases hm.eq_or_lt with rfl | hm_lt
        · exact heq₁.symm
        · exact (hfix₁ m hm_lt).trans (apply_eq_of_lt_firstDiff h.2 m hm_lt).symm
    · have hne₁ : σ ≠ τ₁ := fun heq ↦ hlt_σ₁.ne (congrArg (fun π ↦ π p₀) heq)
      have hB₁ : BruhatLT σ τ₁ := ⟨hle₁, hne₁⟩
      have hdiff₁ : firstDiff hB₁.2 = p₀ := firstDiff_eq_iff _ |>.mpr
        ⟨hlt_σ₁.ne, fun m hm ↦ (apply_eq_of_lt_firstDiff h.2 m hm).trans (hfix₁ m hm).symm⟩
      obtain ⟨n', p', q', _, hpq', hdesc', hle', hagree'⟩ :=
        exists_mulSwapFin_agree_at_firstDiff k hB₁ (by rw [hdiff₁]; omega)
      let p : Fin (n' + 1) → ℕ := Fin.cons p₀ p'
      let q : Fin (n' + 1) → ℕ := Fin.cons q₀ q'
      have hshift : ∀ j : Fin (n' + 1), mulSwapFin τ p q j.succ = mulSwapFin τ₁ p' q' j := by
        intro j; induction j using Fin.induction with
        | zero => rw [mulSwapFin_succ, Fin.castSucc_zero, mulSwapFin_zero, mulSwapFin_zero]; rfl
        | succ i ih => rw [mulSwapFin_succ, Fin.castSucc_succ, ih, mulSwapFin_succ]; rfl
      refine ⟨n' + 1, p, q, Nat.le_add_left 1 n', fun i ↦ Fin.cases hpq₀ hpq' i, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [hshift 0, Fin.castSucc_zero, mulSwapFin_zero, mulSwapFin_zero]; exact hlt₁
        · rw [hshift j.succ, Fin.castSucc_succ, hshift j.castSucc]; exact hdesc' j
      · change BruhatLE σ (mulSwapFin τ p q (Fin.last n').succ)
        rw [hshift (Fin.last n')]; exact hle'
      · intro m hm; change mulSwapFin τ p q (Fin.last n').succ m = σ m
        rw [hshift (Fin.last n')]; exact hagree' m (hdiff₁.symm ▸ hm)

/-- If `σ < τ` in the infinite Bruhat order, there exist `n ≥ 1` and transpositions
`(p k, q k)` (`p k < q k`) whose partial products strictly descend from `τ`, remain `≥ σ` in
`BruhatLE`, agree with `σ` on `{0, …, firstDiff h.2}`, and strictly increase `firstDiff` whenever
the terminal product is distinct from `σ`. -/
theorem exists_mulSwapFin_firstDiff_lt {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    ∃ (n : ℕ) (p q : Fin n → ℕ),
      1 ≤ n ∧
      (∀ k : Fin n, p k < q k) ∧
      (∀ k : Fin n, BruhatLT (mulSwapFin τ p q k.succ) (mulSwapFin τ p q k.castSucc)) ∧
      BruhatLE σ (mulSwapFin τ p q (Fin.last n)) ∧
      (∀ m ≤ firstDiff h.2, mulSwapFin τ p q (Fin.last n) m = σ m) ∧
      ∀ h' : σ ≠ mulSwapFin τ p q (Fin.last n), firstDiff h.2 < firstDiff h' := by
  obtain ⟨n, p, q, hn, hpq, hdesc, hle, hagree⟩ :=
    exists_mulSwapFin_agree_at_firstDiff (τ (firstDiff h.2) - σ (firstDiff h.2)) h le_rfl
  refine ⟨n, p, q, hn, hpq, hdesc, hle, hagree, fun h' ↦ ?_⟩
  rw [lt_firstDiff_iff h']
  exact fun m hm ↦ (hagree m hm).symm

/-- Deterministic one-step Bruhat descent state from `{ ρ : Equiv.Perm ℕ // BruhatLE σ ρ }`. -/
private noncomputable def descentStep (σ : Equiv.Perm ℕ)
    (s : { ρ : Equiv.Perm ℕ // BruhatLE σ ρ }) :
    { ρ : Equiv.Perm ℕ // BruhatLE σ ρ } := by
  classical
  exact
    if h : σ = s.1 then s
    else
      let hLT : BruhatLT σ s.1 := ⟨s.2, h⟩
      ⟨s.1 * Equiv.swap (firstDiff h) (nextSwapUpper hLT), (nextSwapUpper_props hLT).2.1⟩

private noncomputable def descentOrbit {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    ℕ → { ρ : Equiv.Perm ℕ // BruhatLE σ ρ }
  | 0 => ⟨τ, h.1⟩
  | n + 1 => descentStep σ (descentOrbit h n)

private lemma descentOrbit_step_of_ne {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) {i : ℕ}
    (hne : σ ≠ (descentOrbit h i).1) :
    (descentOrbit h (i + 1)).1 =
      (descentOrbit h i).1 *
        Equiv.swap (firstDiff hne) (nextSwapUpper ⟨(descentOrbit h i).2, hne⟩) := by
  classical
  change (descentStep σ (descentOrbit h i)).1 = _
  simp only [descentStep, hne, ↓reduceDIte]

/-- If `σ < τ` in the infinite Bruhat order, then either:
1. there exist `n : ℕ` and transpositions `(p i, q i)` with `p i < q i` whose partial products
   strictly descend in `BruhatLT` and terminate at `σ`; or
2. there exist infinite sequences `p q : ℕ → ℕ` with `p i < q i` whose partial products strictly
   descend in `BruhatLT`, stay above `σ` in `BruhatLE`, and converge to `σ` in
   `pointwiseTopology ℕ`. -/
theorem exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT {σ τ : Equiv.Perm ℕ} (h : BruhatLT σ τ) :
    (∃ (n : ℕ) (p q : Fin n → ℕ),
      (∀ i : Fin n, p i < q i) ∧
      (∀ i : Fin n, BruhatLT (mulSwapFin τ p q i.succ) (mulSwapFin τ p q i.castSucc)) ∧
      mulSwapFin τ p q (Fin.last n) = σ) ∨
    (∃ p q : ℕ → ℕ,
      (∀ i : ℕ, p i < q i) ∧
      (∀ i : ℕ, BruhatLT (mulSwapSeq τ p q (i + 1)) (mulSwapSeq τ p q i)) ∧
      (∀ i : ℕ, BruhatLE σ (mulSwapSeq τ p q i)) ∧
      Filter.Tendsto (mulSwapSeq τ p q) Filter.atTop
        (@nhds (Equiv.Perm ℕ) (pointwiseTopology ℕ) σ)) := by
  classical
  by_cases hreach : ∃ n : ℕ, (descentOrbit h n).1 = σ
  · left
    let n := Nat.find hreach
    have hn_eq : (descentOrbit h n).1 = σ := Nat.find_spec hreach
    have hne_before : ∀ i : Fin n, σ ≠ (descentOrbit h i.1).1 := fun i heq ↦
      (Nat.find_min hreach i.2) heq.symm
    let p : Fin n → ℕ := fun i ↦ firstDiff (hne_before i)
    let q : Fin n → ℕ := fun i ↦ nextSwapUpper ⟨(descentOrbit h i.1).2, hne_before i⟩
    have horbit : ∀ j : Fin (n + 1), mulSwapFin τ p q j = (descentOrbit h j.1).1 := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [mulSwapFin_succ, ih, Fin.val_succ, Fin.val_castSucc,
          descentOrbit_step_of_ne h (hne_before i)]
    refine ⟨n, p, q, fun i ↦ (nextSwapUpper_props ⟨(descentOrbit h i.1).2, hne_before i⟩).1,
      fun i ↦ ?_, ?_⟩
    · rw [horbit i.succ, horbit i.castSucc, Fin.val_succ, Fin.val_castSucc,
        descentOrbit_step_of_ne h (hne_before i)]
      exact (nextSwapUpper_props ⟨(descentOrbit h i.1).2, hne_before i⟩).2.2.1
    · rw [horbit (Fin.last n), Fin.val_last, hn_eq]
  · right
    have hne : ∀ i : ℕ, σ ≠ (descentOrbit h i).1 := fun i heq ↦ hreach ⟨i, heq.symm⟩
    let hLT : ∀ i : ℕ, BruhatLT σ (descentOrbit h i).1 := fun i ↦
      ⟨(descentOrbit h i).2, hne i⟩
    let p : ℕ → ℕ := fun i ↦ firstDiff (hne i)
    let q : ℕ → ℕ := fun i ↦ nextSwapUpper (hLT i)
    have horbit : ∀ i : ℕ, mulSwapSeq τ p q i = (descentOrbit h i).1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [mulSwapSeq_succ, ih, descentOrbit_step_of_ne h (hne i)]
    have hp_mono : ∀ i : ℕ, p i ≤ p (i + 1) := by
      intro i
      by_contra! hlt_p
      have hstep := nextSwapUpper_props (hLT i)
      have heq1 : (descentOrbit h (i + 1)).1 (p (i + 1)) = (descentOrbit h i).1 (p (i + 1)) := by
        rw [descentOrbit_step_of_ne h (hne i)]
        exact hstep.2.2.2.2.2 (p (i + 1)) hlt_p
      have heq2 : σ (p (i + 1)) = (descentOrbit h i).1 (p (i + 1)) :=
        apply_eq_of_lt_firstDiff (hne i) _ hlt_p
      exact firstDiff_spec (hne (i + 1)) (heq2.trans heq1.symm)
    have hp_mono_le : Monotone p := monotone_nat_of_le_succ hp_mono
    have hp_jump : ∀ N₀ : ℕ, ∃ k : ℕ, p N₀ < p (N₀ + k) := by
      intro N₀
      by_contra! hall
      have hconst : ∀ k : ℕ, p (N₀ + k) = p N₀ := fun k ↦
        le_antisymm (hall k) (hp_mono_le (Nat.le_add_right N₀ k))
      have hdrop : ∀ k : ℕ,
          (descentOrbit h (N₀ + k)).1 (p N₀) + k ≤ (descentOrbit h N₀).1 (p N₀) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep :
              (descentOrbit h ((N₀ + k) + 1)).1 (p (N₀ + k)) <
                (descentOrbit h (N₀ + k)).1 (p (N₀ + k)) := by
            rw [descentOrbit_step_of_ne h (hne (N₀ + k))]
            exact (nextSwapUpper_props (hLT (N₀ + k))).2.2.2.2.1
          rw [hconst k] at hstep
          have hassoc : N₀ + (k + 1) = (N₀ + k) + 1 := (Nat.add_assoc N₀ k 1).symm
          rw [hassoc]
          omega
      have hcontra := hdrop ((descentOrbit h N₀).1 (p N₀) + 1)
      omega
    have hp_unbounded : ∀ M : ℕ, ∃ N : ℕ, M < p N := by
      intro M
      induction M with
      | zero =>
        obtain ⟨k, hk⟩ := hp_jump 0
        exact ⟨k, Nat.lt_of_le_of_lt (Nat.zero_le _) (by simpa using hk)⟩
      | succ M ih =>
        obtain ⟨N₀, hN₀⟩ := ih
        obtain ⟨k, hk⟩ := hp_jump N₀
        exact ⟨N₀ + k, Nat.succ_le_of_lt hN₀ |>.trans_lt hk⟩
    refine ⟨p, q, fun i ↦ (nextSwapUpper_props (hLT i)).1, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · rw [horbit (i + 1), horbit i, descentOrbit_step_of_ne h (hne i)]
      exact (nextSwapUpper_props (hLT i)).2.2.1
    · rw [horbit i]
      exact (descentOrbit h i).2
    · rw [tendsto_pointwiseTopology_iff_eventually_eq_on_Iic]
      intro m
      obtain ⟨N, hN⟩ := hp_unbounded m
      refine ⟨N, fun n hn ℓ hℓ ↦ ?_⟩
      rw [horbit n]
      exact (apply_eq_of_lt_firstDiff (hne n) ℓ (hℓ.trans_lt (hN.trans_le (hp_mono_le hn)))).symm

/-! ### Intended-Domain Dichotomy Benchmarks -/

/-- `Equiv.Perm.infiniteSupportPerm` lies strictly above `1` in the infinite Bruhat order. -/
theorem one_bruhatLT_infiniteSupportPerm : BruhatLT 1 infiniteSupportPerm := by
  rw [one_bruhatLT_iff_ne_one]
  intro heq
  have h0 := congrArg (fun π : Equiv.Perm ℕ ↦ π 0) heq
  simp at h0

private lemma finite_ne_of_mulSwapFin (τ : Equiv.Perm ℕ) {n : ℕ} (p q : Fin n → ℕ)
    (j : Fin (n + 1)) :
    { m : ℕ | mulSwapFin τ p q j m ≠ τ m }.Finite := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    refine (ih.union (({p i, q i} : Finset ℕ).finite_toSet)).subset fun m hm ↦ ?_
    simp only [_root_.Set.mem_ofPred_eq, mulSwapFin_succ, Equiv.Perm.mul_apply] at hm
    by_cases hmpq : m ∈ ({p i, q i} : Finset ℕ)
    · exact Or.inr hmpq
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmpq
      rw [Equiv.swap_apply_of_ne_of_ne hmpq.1 hmpq.2] at hm
      exact Or.inl hm

/-- `Equiv.Perm.infiniteSupportPerm` cannot be reduced to `1` by any finite sequence of right
transposition multiplications, so Case (1) of
`Equiv.Perm.exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT` is impossible for
`(1, infiniteSupportPerm)`. -/
theorem not_exists_mulSwapFin_infiniteSupportPerm_eq_one :
    ¬ ∃ (n : ℕ) (p q : Fin n → ℕ),
        mulSwapFin infiniteSupportPerm p q (Fin.last n) = 1 := by
  rintro ⟨n, p, q, heq⟩
  have hfin := finite_ne_of_mulSwapFin infiniteSupportPerm p q (Fin.last n)
  rw [heq] at hfin
  have hsupp :
      { m : ℕ | infiniteSupportPerm m ≠ m } =
        { m : ℕ | (1 : Equiv.Perm ℕ) m ≠ infiniteSupportPerm m } := by
    ext m
    simp [ne_comm]
  exact infinite_support_infiniteSupportPerm (hsupp ▸ hfin)

/-- Concrete intended-domain witness for Case (2) of
`Equiv.Perm.exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT`: there exist infinite transposition
sequences `(p, q)` strictly descending in `BruhatLT` from `Equiv.Perm.infiniteSupportPerm` and
converging to `1` in `pointwiseTopology ℕ`. -/
theorem exists_mulSwapSeq_infiniteSupportPerm_tendsto_one :
    ∃ p q : ℕ → ℕ,
      (∀ i : ℕ, p i < q i) ∧
      (∀ i : ℕ,
        BruhatLT (mulSwapSeq infiniteSupportPerm p q (i + 1))
          (mulSwapSeq infiniteSupportPerm p q i)) ∧
      (∀ i : ℕ, BruhatLE 1 (mulSwapSeq infiniteSupportPerm p q i)) ∧
      Filter.Tendsto (mulSwapSeq infiniteSupportPerm p q) Filter.atTop
        (@nhds (Equiv.Perm ℕ) (pointwiseTopology ℕ) 1) := by
  rcases exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT one_bruhatLT_infiniteSupportPerm with
    ⟨n, p, q, _, _, heq⟩ | hseq
  · exact False.elim (not_exists_mulSwapFin_infiniteSupportPerm_eq_one ⟨n, p, q, heq⟩)
  · exact hseq

/-- The lower interval below `Equiv.swap 0 1` in `Equiv.Perm.BruhatLE` consists solely of `1` and
`Equiv.swap 0 1`. -/
theorem bruhatLE_swap_zero_one_iff {σ : Equiv.Perm ℕ} :
    BruhatLE σ (Equiv.swap 0 1) ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by
  constructor
  · intro h
    have hbound : ∀ m ≥ 1, ∀ k ≤ m, σ k ≤ m := by
      intro m hm
      have hswap : bruhatUpperLeftCount (Equiv.swap 0 1) m m = m + 1 := by
        rw [bruhatUpperLeftCount_def, ← Nat.card_Iic m]
        refine Finset.card_filter_eq_iff.mpr fun k hk ↦ ?_
        have hkm : k ≤ m := Finset.mem_Iic.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [hm]
        by_cases hk1 : k = 1
        · subst hk1; simp
        · simpa only [Equiv.swap_apply_of_ne_of_ne hk0 hk1] using hkm
      have hle := (bruhatLE_iff_upperLeftCount.mp h) m m
      rw [hswap, bruhatUpperLeftCount_def] at hle
      have heq : ((Finset.Iic m).filter (fun k ↦ σ k ≤ m)).card = (Finset.Iic m).card :=
        le_antisymm (Finset.card_filter_le _ _) (by simpa only [Nat.card_Iic] using hle)
      exact fun k hk ↦ Finset.card_filter_eq_iff.mp heq k (Finset.mem_Iic.mpr hk)
    have hfix : ∀ m ≥ 2, σ m = m := by
      intro m hm
      have hle_m : σ m ≤ m := hbound m (by omega) m le_rfl
      by_contra hne
      have hlt_m : σ m ≤ m - 1 := by omega
      have hsub : (Finset.Iic m).image σ ⊆ Finset.Iic (m - 1) := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.mem_Iic] at hk ⊢
        rcases hk.lt_or_eq with hkm | rfl
        · exact hbound (m - 1) (by omega) k (by omega)
        · exact hlt_m
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ σ.injective, Nat.card_Iic, Nat.card_Iic] at hcard
      omega
    have h0 : σ 0 ≤ 1 := hbound 1 le_rfl 0 (by omega)
    have h1 : σ 1 ≤ 1 := hbound 1 le_rfl 1 le_rfl
    have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by omega)
    rcases (by omega : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0) with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
    · left; ext m
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm
      · simpa using hs0
      · simpa using hs1
      · simpa using hfix m hm
    · right; ext m
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm
      · simpa using hs0
      · simpa using hs1
      · rw [hfix m hm, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rintro (h | h) <;> subst h
    · exact one_bruhatLE _
    · exact bruhatLE_refl _

/-- `Equiv.swap 0 1` lies strictly above `1` in `BruhatLT` and admits no infinite strictly
descending `BruhatLT` chain, showing that Case (1) of
`Equiv.Perm.exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT` is strictly necessary. -/
theorem not_exists_strict_bruhatLT_chain_from_swap_zero_one :
    BruhatLT 1 (Equiv.swap 0 1) ∧
      ¬ ∃ u : ℕ → Equiv.Perm ℕ,
          u 0 = Equiv.swap 0 1 ∧ ∀ i : ℕ, BruhatLT (u (i + 1)) (u i) := by
  have hlt01 : BruhatLT 1 (Equiv.swap 0 1) := by
    simpa using (bruhatLT_mul_swap_iff (τ := Equiv.swap 0 1) (p := 0) (q := 1) Nat.zero_lt_one).mpr
      (by simp)
  refine ⟨hlt01, ?_⟩
  rintro ⟨u, hu0, hstep⟩
  have h1 : BruhatLT (u 1) (Equiv.swap 0 1) := hu0 ▸ hstep 0
  have hu1_eq : u 1 = 1 := by
    rcases bruhatLE_swap_zero_one_iff.mp h1.1 with hu1 | hu1
    · exact hu1
    · exact False.elim (h1.2 hu1)
  have h2 : BruhatLT (u 2) 1 := hu1_eq ▸ hstep 1
  exact h2.2 (bruhatLE_one_iff.mp h2.1)

end TranspositionsAndChains
end Equiv.Perm
end Papers.arxiv_2112_00327
end
