module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09597.BilinearStructure
public import Papers.arxiv_2101_09597.Defs
public import Papers.arxiv_2101_09597.GraphTheory

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Preparatory Lemmas and Initial Upper Bounds for $(3, 2)$-Orthogonal Sets

This module formalizes the preparatory structural, inductive, and Ramsey-theoretic lemmas and the
initial $3 q^{\lfloor n / 2 \rfloor}$ upper bound from Section 3 of `arXiv:2101.09597` (Ali
Mohammadi and Giorgis Petridis, *Almost orthogonal subsets of vector spaces over finite fields*),
all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.isOrthogonalSet_nonOrthNeigh`,
  `Papers.arxiv_2101_09597.coe_nonOrthNeigh_eq_union`,
  `Papers.arxiv_2101_09597.isOrthogonalSubspace_selfOrthSpan`, and
  `Papers.arxiv_2101_09597.nonOrthNeigh_structure`: orthogonality and isotropic-span structure
  of $S_{\bm{s}} = R_{\bm{s}} \sqcup T_{\bm{s}}$.
* `Papers.arxiv_2101_09597.orthogonalSubspace_self_eq_zero` and
  `Papers.arxiv_2101_09597.not_mem_subsetOrthogonal_of_maxOrthogonalDim`: self-orthogonality
  and maximality properties of orthogonal subspaces with at least three elements.
* `Papers.arxiv_2101_09597.nondegenerate_restrict_subsetOrthogonal_singleton`,
  `Papers.arxiv_2101_09597.nondegenerate_restrict_subsetOrthogonal_pair`,
  `Papers.arxiv_2101_09597.subspaceEpsilon_restrict_subsetOrthogonal_pair`,
  `Papers.arxiv_2101_09597.isometryEquiv_blockHyperbolic_iff_restrict_subsetOrthogonal_pair`,
  and `Papers.arxiv_2101_09597.restrict_subsetOrthogonal_pair_degenerate_example`: restriction
  non-degeneracy, $\varepsilon$-invariant conservation, and the four-dimensional counterexample.
* `Papers.arxiv_2101_09597.isOrthogonalSet_sdiff_range_basis`,
  `Papers.arxiv_2101_09597.card_le_piecewise_of_anisotropic`,
  `Papers.arxiv_2101_09597.card_le_maxKLOrthogonalCard_two_two_add_finrank`,
  `Papers.arxiv_2101_09597.coe_eq_firstDecomp`, and
  `Papers.arxiv_2101_09597.card_le_three_mul_pow_half_finrank`: orthogonal-basis complement,
  Ramsey bound on $D$, collinear bound, pair decomposition, and the $3 q^{\lfloor n / 2 \rfloor}$
  upper bound for odd $q$.

## Source correspondence

* Section 3 (`main.tex` lines 407–503): ``, ``,
  ``, ``, and ``.
* Section 3 (`main.tex` lines 506–584): ``, ``,
  ``, ``, and ``.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)
open scoped Matrix

universe u v

/-! ### Neighbourhood orthogonality and decomposition (``) -/

section NonOrthNeighbourhood

/-- For any $(3, 2)$-orthogonal set $S$ with respect to a symmetric bilinear form $B$ and any
$s \in S$, the neighbourhood $S_{\bm{s}} = \text{nonOrthNeigh } B\ S\ s$ is an orthogonal set. -/
theorem isOrthogonalSet_nonOrthNeigh {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S) :
    IsOrthogonalSet B (nonOrthNeigh B S s : Set V) := by
  classical
  obtain ⟨hne0, hkl⟩ := isKLOrthogonal_iff.mp hS
  refine isOrthogonalSet_iff.mpr ⟨fun x hx ↦ hne0 x (mem_nonOrthNeigh_iff.mp hx).1,
    fun x₁ hx₁ x₂ hx₂ hx12 ↦ ?_⟩
  obtain ⟨hx₁S, hx₁s, hBx₁s⟩ := mem_nonOrthNeigh_iff.mp hx₁
  obtain ⟨hx₂S, hx₂s, hBx₂s⟩ := mem_nonOrthNeigh_iff.mp hx₂
  let T : Finset V := {x₁, x₂, s}
  have hTS : (T : Set V) ⊆ (S : Set V) := fun z hz ↦ by
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx₁s]), Finset.card_pair hx₂s]
  obtain ⟨U, hUT, hUcard, hUpair⟩ := hkl T hTS hTcard
  obtain ⟨a, b, hab, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have haT : a ∈ T := hUT (by simp [hUeq]); have hbT : b ∈ T := hUT (by simp [hUeq])
  have hBab : B a b = 0 := hUpair (by simp [hUeq]) (by simp [hUeq]) hab
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at haT hbT
  rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl
  exacts [(hab rfl).elim, hBab, (hBx₁s hBab).elim, (hBsymm.eq _ _).trans hBab, (hab rfl).elim,
    (hBx₂s hBab).elim, (hBx₁s ((hBsymm.eq _ _).trans hBab)).elim,
    (hBx₂s ((hBsymm.eq _ _).trans hBab)).elim, (hab rfl).elim]

/-- `nonSelfOrthNeigh B S s` agrees with `nonSelfOrthSubset B (nonOrthNeigh B S s)`. -/
theorem nonSelfOrthNeigh_eq_nonSelfOrthSubset {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] (B : BilinForm F V) (S : Finset V) (s : V) :
    nonSelfOrthNeigh B S s = nonSelfOrthSubset B (nonOrthNeigh B S s) := by
  ext x; simp [and_assoc]

/-- The parts $R_{\bm{s}}$ and $T_{\bm{s}}$ of $S_{\bm{s}}$ are disjoint. -/
theorem disjoint_selfOrthNeigh_nonSelfOrthNeigh {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] (B : BilinForm F V) (S : Finset V) (s : V) :
    Disjoint (selfOrthNeigh B S s) (nonSelfOrthNeigh B S s) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (mem_nonSelfOrthNeigh_iff.mp hx₂).2.2.2 (mem_selfOrthNeigh_iff.mp hx₁).2.2.2

/-- Membership characterization of the partition $S_{\bm{s}} = R_{\bm{s}} \sqcup T_{\bm{s}}$. -/
theorem mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} {S : Finset V} {s x : V} :
    x ∈ nonOrthNeigh B S s ↔ x ∈ selfOrthNeigh B S s ∨ x ∈ nonSelfOrthNeigh B S s := by
  by_cases hxx : B x x = 0 <;> simp [hxx]

/-- Set-level partition $S_{\bm{s}} = R_{\bm{s}} \cup T_{\bm{s}}$. -/
theorem coe_nonOrthNeigh_eq_union {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (S : Finset V) (s : V) :
    (nonOrthNeigh B S s : Set V) =
      (selfOrthNeigh B S s : Set V) ∪ (nonSelfOrthNeigh B S s : Set V) := by
  ext x; exact mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth

/-- Cardinality identity $|S_{\bm{s}}| = |R_{\bm{s}}| + |T_{\bm{s}}|$. -/
theorem card_nonOrthNeigh_eq_add {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (S : Finset V) (s : V) :
    (nonOrthNeigh B S s).card = (selfOrthNeigh B S s).card + (nonSelfOrthNeigh B S s).card := by
  classical
  have hunion : selfOrthNeigh B S s ∪ nonSelfOrthNeigh B S s = nonOrthNeigh B S s := by
    ext x; simp only [Finset.mem_union, mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth]
  rw [← hunion, Finset.card_union_of_disjoint (disjoint_selfOrthNeigh_nonSelfOrthNeigh B S s)]

/-- For any $(3, 2)$-orthogonal set $S$ with respect to a symmetric bilinear form $B$ and any
$s \in S$, the span $V_{\bm{s}} = \langle R_{\bm{s}} \rangle$ is a totally isotropic orthogonal
subspace. -/
theorem isOrthogonalSubspace_selfOrthSpan {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S) :
    IsOrthogonalSubspace B (selfOrthSpan B S s) ∧
      ∀ x ∈ selfOrthSpan B S s, ∀ y ∈ selfOrthSpan B S s, B x y = 0 := by
  have horth := (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hs)).2
  have hRR : ∀ x ∈ (selfOrthNeigh B S s : Set V), ∀ y ∈ (selfOrthNeigh B S s : Set V),
      B x y = 0 := fun x hx y hy ↦ by
    by_cases hxy : x = y
    · exact hxy ▸ (mem_selfOrthNeigh_iff.mp hx).2.2.2
    · exact horth (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hx))
        (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hy)) hxy
  have hspan : ∀ x ∈ selfOrthSpan B S s, ∀ y ∈ selfOrthSpan B S s, B x y = 0 := fun x hx y hy ↦ by
    rw [selfOrthSpan_def] at hx hy
    induction hx using Submodule.span_induction with
    | mem r hr =>
      induction hy using Submodule.span_induction with
      | mem r' hr' => exact hRR r hr r' hr'
      | zero => simp
      | add _ _ _ _ ihu ihv => simp [ihu, ihv]
      | smul _ _ _ ihu => simp [ihu]
    | zero => simp
    | add _ _ _ _ ihu ihv => simp [ihu, ihv]
    | smul _ _ _ ihu => simp [ihu]
  exact ⟨isOrthogonalSubspace_iff.mpr fun x hx y hy _ ↦ hspan x hx.1 y hy.1, hspan⟩

/-- Every vector in $V_{\bm{s}} = \langle R_{\bm{s}} \rangle$ is self-orthogonal. -/
theorem selfOrthSpan_self_eq_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S)
    {x : V} (hx : x ∈ selfOrthSpan B S s) : B x x = 0 :=
  (isOrthogonalSubspace_selfOrthSpan hBsymm hS hs).2 x hx x hx

/-- Full structural decomposition of $S_{\bm{s}} = R_{\bm{s}} \sqcup T_{\bm{s}}$ for a
non-degenerate symmetric bilinear form $B$ on finite-dimensional $V$. -/
theorem nonOrthNeigh_structure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S) :
    IsOrthogonalSet B (nonOrthNeigh B S s : Set V) ∧
      IsOrthogonalSubspace B (selfOrthSpan B S s) ∧
      (∀ x ∈ selfOrthSpan B S s, B x x = 0) ∧
      (∀ t ∈ nonSelfOrthNeigh B S s, ∀ w ∈ selfOrthSpan B S s, B t w = 0) ∧
      Disjoint (selfOrthSpan B S s : Set V) (nonSelfOrthNeigh B S s : Set V) ∧
      2 * Module.finrank F (selfOrthSpan B S s) + (nonSelfOrthNeigh B S s).card ≤
        Module.finrank F V := by
  have horth := isOrthogonalSet_nonOrthNeigh hBsymm hS hs
  have hstruct := orthogonalSet_span_structure hBnd horth
  have hspan_eq : Submodule.span F {x : V | x ∈ nonOrthNeigh B S s ∧ B x x = 0} =
      selfOrthSpan B S s := by
    rw [show {x : V | x ∈ nonOrthNeigh B S s ∧ B x x = 0} = (selfOrthNeigh B S s : Set V) by
      ext x; simp [and_assoc], selfOrthSpan_def]
  dsimp only at hstruct; rw [hspan_eq, ← nonSelfOrthNeigh_eq_nonSelfOrthSubset] at hstruct
  obtain ⟨hW, hWW, hTW, -, -, hdisj, hdim⟩ := hstruct
  exact ⟨horth, hW, fun x hx ↦ hWW x hx x hx, hTW, hdisj, hdim⟩

end NonOrthNeighbourhood

/-! ### Basic facts about orthogonal subspaces (``) -/

section BasicOrthogonalSubspaces

/-- In an orthogonal subspace containing at least two distinct non-zero vectors, every pair of
vectors is orthogonal. -/
theorem orthogonalSubspace_apply_eq_zero_of_exists_ne {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} {W : Submodule F V} (hW : IsOrthogonalSubspace B W)
    (hcard : ∃ u ∈ W, ∃ v ∈ W, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v) :
    ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
  rw [isOrthogonalSubspace_iff] at hW; intro x hx y hy
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  rcases eq_or_ne x y with rfl | hxy
  · by_cases hneg : -x ≠ x
    · simpa using hW ⟨hx, hx0⟩ ⟨W.neg_mem hx, neg_ne_zero.mpr hx0⟩ hneg.symm
    · push Not at hneg; obtain ⟨u, huW, v, hvW, hu0, hv0, huv⟩ := hcard
      obtain ⟨z, hzW, hz0, hzx⟩ : ∃ z ∈ W, z ≠ 0 ∧ z ≠ x := by
        by_cases hux : u = x
        exacts [⟨v, hvW, hv0, fun hvx ↦ huv (hux.trans hvx.symm)⟩, ⟨u, huW, hu0, hux⟩]
      have hsum_ne0 : x + z ≠ 0 := fun hs ↦ hzx ((eq_neg_of_add_eq_zero_right hs).trans hneg)
      have hx_ne_sum : x ≠ x + z := fun heq ↦ hz0 (by
        have h0 : z = (x + z) - x := by abel
        rwa [← heq, sub_self] at h0)
      have hBsum : B x (x + z) = 0 := hW ⟨hx, hx0⟩ ⟨W.add_mem hx hzW, hsum_ne0⟩ hx_ne_sum
      rwa [map_add, hW ⟨hx, hx0⟩ ⟨hzW, hz0⟩ hzx.symm, add_zero] at hBsum
  · exact hW ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy

/-- Every vector in an orthogonal subspace $W$ with `3 ≤ Nat.card W` satisfies $B(x, x) = 0$. -/
theorem orthogonalSubspace_self_eq_zero {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {W : Submodule F V} (hW : IsOrthogonalSubspace B W)
    (hcard : 3 ≤ Nat.card W) {x : V} (hx : x ∈ W) : B x x = 0 := by
  classical
  have _ : Finite W := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hcard
  have herase : 1 < (Finset.univ.erase (0 : W)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : W)), Finset.card_univ]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp herase
  exact orthogonalSubspace_apply_eq_zero_of_exists_ne hW
    ⟨u.1, u.2, v.1, v.2, Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hu).1,
      Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hv).1, Subtype.coe_ne_coe.mpr huv⟩ x hx x hx

/-- If $W = \langle R \rangle$ is a totally isotropic orthogonal subspace of maximum dimension
`maxOrthogonalDim B`, then no self-orthogonal vector $z \notin W$ is orthogonal to $R$. -/
theorem not_mem_subsetOrthogonal_of_self_eq_zero_of_maxOrthogonalDim {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm)
    {W : Submodule F V} (hW : IsOrthogonalSubspace B W) (hW0 : ∀ x ∈ W, B x x = 0)
    (hmax : Module.finrank F W = maxOrthogonalDim B) {R : Set V} (hR : W = Submodule.span F R)
    {z : V} (hzW : z ∉ W) (hz : IsSelfOrthogonal B z) : z ∉ subsetOrthogonal B R := by
  intro hzR
  have hWW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := fun x hx y hy ↦ by
    rcases eq_or_ne x 0 with rfl | hx0; · simp
    rcases eq_or_ne y 0 with rfl | hy0; · simp
    rcases eq_or_ne x y with rfl | hxy
    exacts [hW0 x hx, (isOrthogonalSubspace_iff.mp hW) ⟨hx, hx0⟩ ⟨hy, hy0⟩ hxy]
  have hzW_orth : ∀ w ∈ W, B z w = 0 := fun w hw ↦ by
    rw [hR] at hw
    induction hw using Submodule.span_induction with
    | mem r hr => exact mem_subsetOrthogonal_iff.mp hzR r hr
    | zero => simp
    | add _ _ _ _ ihu ihv => simp [ihu, ihv]
    | smul _ _ _ ihu => simp [ihu]
  let W' : Submodule F V := (F ∙ z) ⊔ W
  have hW'_orth : IsOrthogonalSubspace B W' := by
    refine isOrthogonalSubspace_iff.mpr fun u₁ hu₁ u₂ hu₂ _ ↦ ?_
    obtain ⟨a₁, ha₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hu₁.1
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
    obtain ⟨a₂, ha₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hu₂.1
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
    simp [(isSelfOrthogonal_iff.mp hz).2, hzW_orth w₂ hw₂,
      (hBsymm.eq w₁ z).trans (hzW_orth w₁ hw₁), hWW w₁ hw₁ w₂ hw₂]
  have heq : W = W' := Submodule.eq_of_le_of_finrank_le le_sup_right
    (hmax ▸ finrank_le_maxOrthogonalDim hW'_orth)
  exact hzW (heq.symm ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self z))

/-- If $W = \langle R \rangle$ is an orthogonal subspace of maximum dimension with
`3 ≤ Nat.card W` and $z \notin W$ is self-orthogonal, then $z \notin R^\perp$. -/
theorem not_mem_subsetOrthogonal_of_maxOrthogonalDim {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm)
    {W : Submodule F V} (hW : IsOrthogonalSubspace B W) (hcard : 3 ≤ Nat.card W)
    (hmax : Module.finrank F W = maxOrthogonalDim B) {R : Set V} (hR : W = Submodule.span F R)
    {z : V} (hzW : z ∉ W) (hz : IsSelfOrthogonal B z) : z ∉ subsetOrthogonal B R :=
  not_mem_subsetOrthogonal_of_self_eq_zero_of_maxOrthogonalDim hBsymm hW
    (fun _ hx ↦ orthogonalSubspace_self_eq_zero hW hcard hx) hmax hR hzW hz

end BasicOrthogonalSubspaces

/-! ### Restriction and induction lemmas (`` and ``) -/

section RestrictionInduction

private lemma range_pair_eq {α : Type*} (v w : α) : Set.range ![v, w] = ({v, w} : Set α) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
    by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

/-- Symmetry is preserved when restricting a bilinear form to any submodule. -/
theorem isSymm_restrict {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) (W : Submodule F V) :
    (B.restrict W).IsSymm :=
  ⟨fun x y ↦ hBsymm.eq x.1 y.1⟩

/-- Restricting a non-degenerate symmetric bilinear form to $\{z\}^\perp$ for a
non-self-orthogonal vector $z$ preserves non-degeneracy and drops the dimension by $1$. -/
theorem nondegenerate_restrict_subsetOrthogonal_singleton {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {z : V} (hz : B z z ≠ 0) :
    (B.restrict (subsetOrthogonal B ({z} : Set V))).Nondegenerate ∧
      Module.finrank F (subsetOrthogonal B ({z} : Set V)) + 1 = Module.finrank F V := by
  rw [subsetOrthogonal_eq_orthogonal_span hBsymm]
  exact ⟨B.nondegenerate_restrict_orthogonal_of_isCompl hBsymm.isRefl hBnd
      (B.isCompl_span_singleton_orthogonal_of_isUnit z (IsUnit.mk0 _ hz)),
    B.finrank_orthogonal_span_singleton_add_one hz⟩

/-- For linearly independent vectors $v, w \in V$ and a non-degenerate symmetric bilinear form
$B$, the orthogonal complement $\{v, w\}^\perp$ has codimension $2$ in $V$. -/
theorem finrank_subsetOrthogonal_pair {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {v w : V} (hvw : LinearIndependent F ![v, w]) :
    Module.finrank F (subsetOrthogonal B ({v, w} : Set V)) + 2 = Module.finrank F V := by
  have hdimP : Module.finrank F (Submodule.span F ({v, w} : Set V)) = 2 := by
    rw [← range_pair_eq]; simpa using finrank_span_eq_card hvw
  have hle : 2 ≤ Module.finrank F V := hdimP ▸ Submodule.finrank_le _
  rw [subsetOrthogonal_eq_orthogonal_span hBsymm, B.finrank_orthogonal hBnd, hdimP]; omega

/-- If $v, w \in V$ are linearly independent and $B(v, w)^2 \neq B(v, v) B(w, w)$ for a
non-degenerate symmetric bilinear form $B$, then $V = \langle v, w \rangle \oplus \{v, w\}^\perp$
and $B|_{\{v, w\}^\perp}$ is non-degenerate and symmetric. -/
theorem isCompl_and_nondegenerate_restrict_subsetOrthogonal_pair {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {v w : V} (hvw : LinearIndependent F ![v, w])
    (hdet : B v w ^ 2 ≠ B v v * B w w) :
    IsCompl (Submodule.span F ({v, w} : Set V)) (subsetOrthogonal B ({v, w} : Set V)) ∧
      (B.restrict (subsetOrthogonal B ({v, w} : Set V))).Nondegenerate ∧
      (B.restrict (subsetOrthogonal B ({v, w} : Set V))).IsSymm := by
  have hdimP : Module.finrank F (Submodule.span F ({v, w} : Set V)) = 2 := by
    rw [← range_pair_eq]; simpa using finrank_span_eq_card hvw
  have hdimU := finrank_subsetOrthogonal_pair hBsymm hBnd hvw
  let P := Submodule.span F ({v, w} : Set V)
  let U := subsetOrthogonal B ({v, w} : Set V)
  have hdisj : Disjoint P U := by
    rw [Submodule.disjoint_def]
    intro x hxP hxU
    rw [show P = Submodule.span F (Set.range ![v, w]) by dsimp [P]; rw [range_pair_eq],
      Submodule.mem_span_range_iff_exists_fun] at hxP
    obtain ⟨c, rfl⟩ := hxP
    rw [Fin.sum_univ_two] at hxU ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxU ⊢
    have h1 : B (c 0 • v + c 1 • w) v = 0 := mem_subsetOrthogonal_iff.mp hxU v (by simp)
    have h2 : B (c 0 • v + c 1 • w) w = 0 := mem_subsetOrthogonal_iff.mp hxU w (by simp)
    simp only [BilinForm.add_left, BilinForm.smul_left, hBsymm.eq w v] at h1 h2
    have hΔ : B v v * B w w - B v w ^ 2 ≠ 0 := sub_ne_zero.mpr hdet.symm
    have hc0 : c 0 * (B v v * B w w - B v w ^ 2) = 0 := by
      linear_combination B w w * h1 - B v w * h2
    have hc1 : c 1 * (B v v * B w w - B v w ^ 2) = 0 := by
      linear_combination B v v * h2 - B v w * h1
    simp [(mul_eq_zero.mp hc0).resolve_right hΔ, (mul_eq_zero.mp hc1).resolve_right hΔ]
  have hsup_dim : Module.finrank F ↥(P ⊔ U) = Module.finrank F V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P U
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    dsimp only [P, U] at h ⊢; omega
  have hcompl : IsCompl P U :=
    ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsup_dim)⟩
  have hU_eq : U = B.orthogonal P := subsetOrthogonal_eq_orthogonal_span hBsymm {v, w}
  have hndU : (B.restrict U).Nondegenerate := hU_eq.symm ▸
    B.nondegenerate_restrict_orthogonal_of_isCompl hBsymm.isRefl hBnd (hU_eq ▸ hcompl)
  exact ⟨hcompl, hndU, isSymm_restrict hBsymm U⟩

/-- Restriction to $\{v, w\}^\perp$ preserves non-degeneracy and symmetry whenever $v, w$ are
linearly independent and $B(v, w)^2 \neq B(v, v) B(w, w)$. -/
theorem nondegenerate_restrict_subsetOrthogonal_pair {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {v w : V} (hvw : LinearIndependent F ![v, w])
    (hdet : B v w ^ 2 ≠ B v v * B w w) :
    (B.restrict (subsetOrthogonal B ({v, w} : Set V))).Nondegenerate ∧
      (B.restrict (subsetOrthogonal B ({v, w} : Set V))).IsSymm :=
  (isCompl_and_nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw hdet).2

/-- Over any field of characteristic different from $2$, when $b \neq 0$, the $2 \times 2$ matrix
$\begin{pmatrix} a & b \\ b & 0 \end{pmatrix}$ is congruent to $\mathrm{diag}(1, -1)$. -/
theorem isMatrixCongruent_two_by_two_hyperbolic_diag {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) (a : F) {b : F} (hb : b ≠ 0) :
    IsMatrixCongruent !![a, b; b, (0 : F)] !![1, 0; 0, (-1 : F)] := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let α : F := (a + b ^ 2) / (2 * b)
  let δ : F := (a - b ^ 2) / (2 * b)
  have hsub : b = α + -δ := by dsimp [α, δ]; field_simp [h2, hb]; ring
  have hsq : a = α * α + -(δ * δ) := by dsimp [α, δ]; field_simp [h2, hb]; ring
  refine isMatrixCongruent_iff.mpr ⟨!![α, 1; δ, 1], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    exact IsUnit.mk0 _ (by rw [show α * 1 - 1 * δ = α + -δ by ring, ← hsub]; exact hb)
  · rw [hsq, hsub]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- If $v, w \in V$ are linearly independent, $B(v, w) \neq 0$, and $B(w, w) = 0$, then
$B|_{\{v, w\}^\perp}$ is non-degenerate and satisfies
$\varepsilon(B|_{\{v, w\}^\perp}) = \varepsilon(B)$. -/
theorem subspaceEpsilon_restrict_subsetOrthogonal_pair {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {v w : V} (hvw : LinearIndependent F ![v, w]) (hb : B v w ≠ 0)
    (hc : B w w = 0) (γ : F) :
    (B.restrict (subsetOrthogonal B ({v, w} : Set V))).Nondegenerate ∧
      subspaceEpsilon γ (B.restrict (subsetOrthogonal B ({v, w} : Set V))) =
        subspaceEpsilon γ B := by
  have hdet_ne : B v w ^ 2 ≠ B v v * B w w := by rw [hc, mul_zero]; exact pow_ne_zero 2 hb
  obtain ⟨hcompl, hndU, -⟩ :=
    isCompl_and_nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw hdet_ne
  refine ⟨hndU, ?_⟩
  let P := Submodule.span F ({v, w} : Set V)
  let U := subsetOrthogonal B ({v, w} : Set V)
  let m := Module.finrank F U
  let b₁ : Module.Basis (Fin 2) F P := (Module.Basis.span hvw).map
    (LinearEquiv.ofEq _ _ (congr_arg (Submodule.span F) (range_pair_eq v w)))
  let b₂ : Module.Basis (Fin m) F U := Module.finBasis F U
  let b_sum : Module.Basis (Fin 2 ⊕ Fin m) F V :=
    (b₁.prod b₂).map (P.prodEquivOfIsCompl U hcompl)
  have hbs_inl : ∀ i : Fin 2, b_sum (Sum.inl i) = (b₁ i : V) := fun i ↦ by
    simp [b_sum, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
  have hbs_inr : ∀ j : Fin m, b_sum (Sum.inr j) = (b₂ j : V) := fun j ↦ by
    simp [b_sum, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
  have horth_PU : ∀ p ∈ P, ∀ u ∈ U, B p u = 0 := fun p hp u hu ↦ by
    have hu' : u ∈ B.orthogonal P := by rwa [← subsetOrthogonal_eq_orthogonal_span hBsymm]
    exact hu' p hp
  let b_fin : Module.Basis (Fin (2 + m)) F V := b_sum.reindex finSumFinEquiv
  let M₁ : Matrix (Fin 2) (Fin 2) F := !![B v v, B v w; B v w, 0]
  let M₂ : Matrix (Fin m) (Fin m) F := BilinForm.toMatrix b₂ (B.restrict U)
  have hmat : BilinForm.toMatrix b_fin B = matrixDirectSum M₁ M₂ := by
    rw [matrixDirectSum_def]
    ext r s
    obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
    obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective s
    simp only [b_fin, BilinForm.toMatrix_apply, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases r' with i | i <;> rcases s' with j | j
    · rw [hbs_inl, hbs_inl]; fin_cases i <;> fin_cases j <;> simp [M₁, b₁, hc, hBsymm.eq w v]
    · rw [hbs_inl, hbs_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact horth_PU (b₁ i) (b₁ i).2 (b₂ j) (b₂ j).2
    · rw [hbs_inr, hbs_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hBsymm.eq]
      exact horth_PU (b₁ j) (b₁ j).2 (b₂ i) (b₂ i).2
    · rw [hbs_inr, hbs_inr, Matrix.fromBlocks_apply₂₂]; simp [M₂, BilinForm.restrict_apply]
  have hdet_rel : (BilinForm.toMatrix b_fin B).det = -(B v w ^ 2) * M₂.det := by
    rw [hmat, det_matrixDirectSum, show M₁.det = -(B v w ^ 2) by
      dsimp [M₁]; rw [Matrix.det_fin_two_of]; ring]
  have hsign : (-1 : F) ^ ((2 + m) / 2) * (BilinForm.toMatrix b_fin B).det =
      ((-1 : F) ^ (m / 2) * M₂.det) * B v w ^ 2 := by
    rw [show (2 + m) / 2 = 1 + m / 2 by omega, pow_add, pow_one, hdet_rel]; ring
  have hdet0 : (BilinForm.toMatrix b_fin B).det = 0 ↔ M₂.det = 0 := by
    rw [hdet_rel, mul_eq_zero]; simp [pow_ne_zero 2 hb]
  have hsq_iff : IsSquare ((-1 : F) ^ ((2 + m) / 2) * (BilinForm.toMatrix b_fin B).det) ↔
      IsSquare ((-1 : F) ^ (m / 2) * M₂.det) := by
    rw [hsign]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r / B v w, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r * B v w, by rw [hr]; ring⟩⟩
    rw [div_mul_div_comm, ← hr, sq, mul_div_cancel_right₀ _ (mul_ne_zero hb hb)]
  rw [subspaceEpsilon_eq_of_basis b₂ γ (B.restrict U), subspaceEpsilon_eq_of_basis b_fin γ B]
  classical
  change (if M₂.det = 0 then 0 else if IsSquare ((-1 : F) ^ (m / 2) * M₂.det) then 1 else γ) =
    (if (BilinForm.toMatrix b_fin B).det = 0 then 0
      else if IsSquare ((-1 : F) ^ ((2 + m) / 2) * (BilinForm.toMatrix b_fin B).det) then 1
      else γ)
  simp only [hdet0, hsq_iff]

/-- Coordinate specialization of `subspaceEpsilon_restrict_subsetOrthogonal_pair` to $F^n$. -/
theorem epsilon_restrict_subsetOrthogonal_pair_of_isometryEquiv {F : Type*} [Field F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {v w : Fin n → F} (hvw : LinearIndependent F ![v, w]) (hb : B v w ≠ 0) (hc : B w w = 0)
    {B' : BilinForm F (Fin (n - 2) → F)}
    (e : (B.restrict (subsetOrthogonal B ({v, w} : Set (Fin n → F)))).IsometryEquiv B') (γ : F) :
    epsilon γ B' = epsilon γ B := by
  have h := (subspaceEpsilon_restrict_subsetOrthogonal_pair hBsymm hBnd hvw hb hc γ).2
  rwa [subspaceEpsilon_eq_of_isometryEquiv e γ, subspaceEpsilon_pi_eq_epsilon,
    subspaceEpsilon_pi_eq_epsilon] at h

private lemma nonempty_isometryEquiv_blockHyperbolic_iff_forall_self_eq_zero {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {m : ℕ}
    (hm : Module.finrank (ZMod 2) V = 2 * m) {B : BilinForm (ZMod 2) V} (hBnd : B.Nondegenerate) :
    Nonempty (B.IsometryEquiv (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))) ↔
      ∀ x : V, B x x = 0 := by
  constructor
  · rintro ⟨e⟩ x
    rw [← e.map_app]
    exact Matrix.isAlt_toBilin'_blockHyperbolic CharTwo.two_eq_zero m (e x)
  · intro halt
    obtain ⟨-, h⟩ := charTwo_even_and_isometryEquiv_blockHyperbolic hBnd halt
    rwa [hm, Nat.mul_div_right m (by omega)] at h

/-- Over $\mathbb{F}_2$, if $v, w \in V$ are linearly independent with $B(v, w) \neq 0$ and
$B(v, v) = B(w, w) = 0$ in dimension $2(m + 1)$, then $B$ is isometric to
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (m + 1))` if and only if $B|_{\{v, w\}^\perp}$
is isometric to `Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)`. -/
theorem isometryEquiv_blockHyperbolic_iff_restrict_subsetOrthogonal_pair {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {m : ℕ}
    (hn : Module.finrank (ZMod 2) V = 2 * (m + 1)) {B : BilinForm (ZMod 2) V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {v w : V}
    (hvw : LinearIndependent (ZMod 2) ![v, w]) (hb : B v w ≠ 0) (ha : B v v = 0)
    (hc : B w w = 0) :
    Nonempty (B.IsometryEquiv (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (m + 1)))) ↔
      Nonempty ((B.restrict (subsetOrthogonal B ({v, w} : Set V))).IsometryEquiv
        (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))) := by
  have hdet_ne : B v w ^ 2 ≠ B v v * B w w := by rw [hc, mul_zero]; exact pow_ne_zero 2 hb
  obtain ⟨hcompl, hndU, -⟩ :=
    isCompl_and_nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw hdet_ne
  let P := Submodule.span (ZMod 2) ({v, w} : Set V)
  let U := subsetOrthogonal B ({v, w} : Set V)
  have hdim_pair := finrank_subsetOrthogonal_pair hBsymm hBnd hvw
  have hdimU : Module.finrank (ZMod 2) U = 2 * m := by dsimp only [U]; omega
  rw [nonempty_isometryEquiv_blockHyperbolic_iff_forall_self_eq_zero hn hBnd,
    nonempty_isometryEquiv_blockHyperbolic_iff_forall_self_eq_zero hdimU hndU]
  refine ⟨fun hall u ↦ hall u.1, fun hallU x ↦ ?_⟩
  have hx_top : x ∈ (P ⊔ U : Submodule (ZMod 2) V) := by
    rw [codisjoint_iff.mp hcompl.2]; exact Submodule.mem_top
  obtain ⟨p, hpP, u, huU, rfl⟩ := Submodule.mem_sup.mp hx_top
  have hu_orth : u ∈ B.orthogonal P := by rwa [← subsetOrthogonal_eq_orthogonal_span hBsymm]
  have hpu : B p u = 0 := hu_orth p hpP
  have hup : B u p = 0 := (hBsymm.eq u p).trans hpu
  have huu : B u u = 0 := hallU ⟨u, huU⟩
  have hpp : B p p = 0 := by
    have hpP' : p ∈ Submodule.span (ZMod 2) (Set.range ![v, w]) := by
      dsimp only [P] at hpP; rwa [range_pair_eq]
    rw [Submodule.mem_span_range_iff_exists_fun] at hpP'
    obtain ⟨c, rfl⟩ := hpP'
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, BilinForm.add_left, BilinForm.add_right,
      BilinForm.smul_left, BilinForm.smul_right, ha, hc, hBsymm.eq w v]
    rw [show c 0 * (c 0 * 0 + c 1 * B v w) + c 1 * (c 0 * B v w + c 1 * 0) =
      (c 0 * c 1 * B v w) + (c 0 * c 1 * B v w) by ring]
    exact CharTwo.add_self_eq_zero _
  simp [BilinForm.add_right, hpp, hpu, hup, huu]

/-- Coordinate specialization of `isometryEquiv_blockHyperbolic_iff_restrict_subsetOrthogonal_pair`
to $\mathbb{F}_2^{2(m + 1)}$. -/
theorem equivalent_blockHyperbolic_iff_restrict_subsetOrthogonal_pair {m : ℕ}
    {B : BilinForm (ZMod 2) (Fin (2 * (m + 1)) → ZMod 2)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {v w : Fin (2 * (m + 1)) → ZMod 2}
    (hvw : LinearIndependent (ZMod 2) ![v, w]) (hb : B v w ≠ 0) (ha : B v v = 0)
    (hc : B w w = 0) :
    B.Equivalent (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) (m + 1))) ↔
      Nonempty ((B.restrict (subsetOrthogonal B ({v, w} : Set _))).IsometryEquiv
        (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m))) :=
  isometryEquiv_blockHyperbolic_iff_restrict_subsetOrthogonal_pair
    (Module.finrank_fin_fun (ZMod 2)) hBsymm hBnd hvw hb ha hc

/-- Over $\mathbb{F}_2$ in even dimension $n \ge 4$, under the hypotheses of the hyperbolic
induction lemma, $B$ is equivalent to the dot product on $\mathbb{F}_2^n$ if and only if
$B|_{\{v, w\}^\perp}$ is isometric to the dot product on $\mathbb{F}_2^{n - 2}$. -/
theorem equivalent_dotProductForm_iff_restrict_subsetOrthogonal_pair {n : ℕ} (hev : Even n)
    (hn4 : 4 ≤ n) {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {v w : Fin n → ZMod 2} (hvw : LinearIndependent (ZMod 2) ![v, w])
    (hb : B v w ≠ 0) (ha : B v v = 0) (hc : B w w = 0) :
    B.Equivalent (dotProductForm (ZMod 2) n) ↔
      Nonempty ((B.restrict (subsetOrthogonal B ({v, w} : Set (Fin n → ZMod 2)))).IsometryEquiv
        (dotProductForm (ZMod 2) (n - 2))) := by
  let U := subsetOrthogonal B ({v, w} : Set (Fin n → ZMod 2))
  have hdet_ne : B v w ^ 2 ≠ B v v * B w w := by rw [hc, mul_zero]; exact pow_ne_zero 2 hb
  obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw hdet_ne
  have hdimU : Module.finrank (ZMod 2) U = n - 2 := by
    have h := finrank_subsetOrthogonal_pair hBsymm hBnd hvw
    rw [Module.finrank_fin_fun] at h; dsimp only [U]; omega
  have hevU : Even (n - 2) := by obtain ⟨k, rfl⟩ := hev; exact ⟨k - 1, by omega⟩
  obtain ⟨B', ⟨eU⟩, hB'symm, hB'nd, -⟩ :=
    exists_isometryEquiv_pi_of_finrank_eq hdimU (B.restrict U)
  have hclassB := charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even hev hBsymm hBnd
  have hclassU := charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even hevU
    (hB'symm hsymmU) (hB'nd hndU)
  have hiff_hyp := isometryEquiv_blockHyperbolic_iff_restrict_subsetOrthogonal_pair
    (m := n / 2 - 1) (by rw [Module.finrank_fin_fun]; obtain ⟨k, rfl⟩ := hev; omega)
    hBsymm hBnd hvw hb ha hc
  rw [show n / 2 - 1 + 1 = n / 2 by omega] at hiff_hyp
  rw [show n / 2 - 1 = (n - 2) / 2 by omega] at hiff_hyp
  have hU_hyp :
      Nonempty ((B.restrict U).IsometryEquiv
        (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) ((n - 2) / 2)))) ↔
      Nonempty (B'.IsometryEquiv
        (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) ((n - 2) / 2)))) :=
    ⟨fun ⟨e⟩ ↦ ⟨eU.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eU.trans e⟩⟩
  rw [show (Nonempty ((B.restrict U).IsometryEquiv (dotProductForm (ZMod 2) (n - 2))) ↔
      B'.Equivalent (dotProductForm (ZMod 2) (n - 2))) from
    ⟨fun ⟨e⟩ ↦ ⟨eU.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨eU.trans e⟩⟩]
  exact ⟨fun hdot ↦ hclassU.1.resolve_right
      (mt (hiff_hyp.mpr ∘ hU_hyp.mpr) fun hhyp ↦ hclassB.2.1 (by omega) ⟨hdot, hhyp⟩),
    fun hdotU ↦ hclassB.1.resolve_right
      (mt (hU_hyp.mp ∘ hiff_hyp.mp) fun hhypU ↦ hclassU.2.1 (by omega) ⟨hdotU, hhypU⟩)⟩

/-- Four-dimensional example demonstrating that `B v w ^ 2 ≠ B v v * B w w` is necessary for the
non-degeneracy of $B|_{\{v, w\}^\perp}$: for $B = \text{evenNormalForm } 4\ 1$,
$v = (1, 0, 0, 0)$, and $w = (1, 1, 1, 0)$, $w - v \neq 0$ lies in
$\langle v, w \rangle \cap \{v, w\}^\perp$ and $B|_{\{v, w\}^\perp}$ is degenerate. -/
theorem restrict_subsetOrthogonal_pair_degenerate_example {F : Type*} [Field F] :
    let B : BilinForm F (Fin 4 → F) := evenNormalForm 4 1
    let v : Fin 4 → F := ![1, 0, 0, 0]
    let w : Fin 4 → F := ![1, 1, 1, 0]
    B.IsSymm ∧ B.Nondegenerate ∧ LinearIndependent F ![v, w] ∧
      B v v = 1 ∧ B v w = 1 ∧ B w w = 1 ∧ B v w ^ 2 = B v v * B w w ∧ w - v ≠ 0 ∧
      w - v ∈ Submodule.span F ({v, w} : Set (Fin 4 → F)) ⊓
        subsetOrthogonal B ({v, w} : Set (Fin 4 → F)) ∧
      ¬ (B.restrict (subsetOrthogonal B ({v, w} : Set (Fin 4 → F)))).Nondegenerate := by
  dsimp only
  let B : BilinForm F (Fin 4 → F) := evenNormalForm 4 1
  let v : Fin 4 → F := ![1, 0, 0, 0]; let w : Fin 4 → F := ![1, 1, 1, 0]
  have hvv : B v v = 1 := by simp [B, evenNormalForm_apply, Fin.sum_univ_four, v]
  have hvw_val : B v w = 1 := by simp [B, evenNormalForm_apply, Fin.sum_univ_four, v, w]
  have hww : B w w = 1 := by simp [B, evenNormalForm_apply, Fin.sum_univ_four, w]
  have hli : LinearIndependent F ![v, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, v, w] at h0 h1
    have hc1 : c 1 = 0 := by simpa using h1
    have hc0 : c 0 = 0 := by simpa [hc1] using h0
    fin_cases i <;> assumption
  have hwv_ne : w - v ≠ 0 := fun h ↦ by have h1 := congr_fun h 1; simp [v, w] at h1
  have hwv_orth : w - v ∈ subsetOrthogonal B ({v, w} : Set (Fin 4 → F)) :=
    mem_subsetOrthogonal_iff.mpr (by
      rintro x (rfl | rfl) <;> simp [B, evenNormalForm_apply, Fin.sum_univ_four, v, w])
  have hdeg : ¬ (B.restrict (subsetOrthogonal B ({v, w} : Set (Fin 4 → F)))).Nondegenerate :=
    fun hnd ↦ hwv_ne (Submodule.disjoint_def.mp
      (B.disjoint_orthogonal_of_restrict_nondegenerate hnd) (w - v) hwv_orth fun u hu ↦ by
        have huv : B u v = 0 := mem_subsetOrthogonal_iff.mp hu v (by simp)
        have huw : B u w = 0 := mem_subsetOrthogonal_iff.mp hu w (by simp)
        simp only [B, evenNormalForm_apply, Fin.sum_univ_four, v, w, Pi.sub_apply] at huv huw ⊢
        norm_num at huv huw ⊢; linear_combination huw - huv)
  exact ⟨isSymm_evenNormalForm 4 1, nondegenerate_evenNormalForm 4 one_ne_zero, hli, hvv, hvw_val,
    hww, by rw [hvv, hvw_val, hww]; ring, hwv_ne,
    ⟨Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)),
      hwv_orth⟩, hdeg⟩

end RestrictionInduction

/-! ### Orthogonal bases and Ramsey bound on $D$ (`` and ``) -/

section OrthogonalBasisAndRamsey

/-- If $S$ is a $(3, 2)$-orthogonal set with respect to a symmetric bilinear form $B$ and $b$ is
an orthogonal basis of $V$ whose vectors all belong to $S$, then $S \setminus \mathrm{range}(b)$
is an orthogonal set. -/
theorem isOrthogonalSet_sdiff_range_basis {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite ι] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Set V}
    (hS : IsKLOrthogonal B 3 2 S) (b : Module.Basis ι F V) (hbS : Set.range b ⊆ S)
    (hb_orth : Pairwise fun i j ↦ B (b i) (b j) = 0) :
    IsOrthogonalSet B (S \ Set.range b) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hne0, hkl⟩ := isKLOrthogonal_iff.mp hS
  refine isOrthogonalSet_iff.mpr ⟨fun x hx ↦ hne0 x hx.1, fun x hx y hy hxy ↦ ?_⟩
  by_contra hBxy
  change B x y ≠ 0 at hBxy
  have hcoord : ∀ (i : ι) (z : V), B (b i) z = b.repr z i * B (b i) (b i) := fun i z ↦ by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hb_orth hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hexp : B x y = ∑ i : ι, b.repr x i * (b.repr y i * B (b i) (b i)) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [BilinForm.sum_left]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [BilinForm.smul_left, hcoord i y]
  obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hexp ▸ hBxy)
  have hbx_ne : B (b i) x ≠ 0 := by
    rw [hcoord i x]; intro h0; apply hi_ne
    rw [show b.repr x i * (b.repr y i * B (b i) (b i)) =
      b.repr y i * (b.repr x i * B (b i) (b i)) by ring, h0, mul_zero]
  have hby_ne : B (b i) y ≠ 0 := (hcoord i y).symm ▸ right_ne_zero_of_mul hi_ne
  have hx_nb : x ≠ b i := fun h ↦ hx.2 ⟨i, h.symm⟩
  have hy_nb : y ≠ b i := fun h ↦ hy.2 ⟨i, h.symm⟩
  let T : Finset V := {x, y, b i}
  have hTS : (T : Set V) ⊆ S := fun z hz ↦ by
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl; exacts [hx.1, hy.1, hbS ⟨i, rfl⟩]
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx_nb]), Finset.card_pair hy_nb]
  obtain ⟨U, hUT, hUcard, hUpair⟩ := hkl T hTS hTcard
  obtain ⟨u, w, huw, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have huT : u ∈ T := hUT (by simp [hUeq])
  have hwT : w ∈ T := hUT (by simp [hUeq])
  have hBuw : B u w = 0 := hUpair (by simp [hUeq]) (by simp [hUeq]) huw
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT hwT
  rcases huT with rfl | rfl | rfl <;> rcases hwT with rfl | rfl | rfl
  exacts [huw rfl, hBxy hBuw, hbx_ne ((hBsymm.eq (b i) u).trans hBuw),
    hBxy ((hBsymm.eq w u).trans hBuw), huw rfl, hby_ne ((hBsymm.eq (b i) u).trans hBuw),
    hbx_ne hBuw, hby_ne hBuw, huw rfl]

/-- Any finite pairwise orthogonal family of non-self-orthogonal vectors is linearly
independent. -/
theorem linearIndependent_of_pairwise_ortho_of_anisotropic {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} {U : Finset V}
    (hpair : (U : Set V).Pairwise fun x y ↦ B x y = 0) (hani : ∀ x ∈ U, B x x ≠ 0) :
    LinearIndependent F (Subtype.val : ↥U → V) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hBi : B i.1 (∑ j : ↥U, g j • j.1) = 0 := by rw [hg, map_zero]
  rw [map_sum, Finset.sum_eq_single i] at hBi
  · simp only [map_smul, smul_eq_mul, mul_eq_zero] at hBi
    exact hBi.resolve_right (hani i.1 i.2)
  · intro j _ hji; simp [hpair i.2 j.2 (Subtype.coe_ne_coe.mpr hji.symm)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Any finite pairwise orthogonal subset of non-self-orthogonal vectors in $V$ has cardinality at
most $\dim_F(V)$. -/
theorem card_le_finrank_of_isOrthogonalSet_of_anisotropic {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} {U : Finset V}
    (hpair : (U : Set V).Pairwise fun x y ↦ B x y = 0) (hani : ∀ x ∈ U, B x x ≠ 0) :
    U.card ≤ Module.finrank F V := by
  simpa using
    (linearIndependent_of_pairwise_ortho_of_anisotropic hpair hani).fintype_card_le_finrank

private lemma isOrthogonalSet_sdiff_of_card_eq_finrank {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Set V}
    (hS : IsKLOrthogonal B 3 2 S) {C : Finset V} (hCS : (C : Set V) ⊆ S)
    (hCorth : IsOrthogonalSet B (C : Set V)) (hani : ∀ x ∈ C, B x x ≠ 0)
    (hCcard : C.card = Module.finrank F V) : IsOrthogonalSet B (S \ (C : Set V)) := by
  have hC_li :=
    linearIndependent_of_pairwise_ortho_of_anisotropic (isOrthogonalSet_iff.mp hCorth).2 hani
  have hC_fcard : Fintype.card ↥C = Module.finrank F V := by simp [hCcard]
  let b : Module.Basis ↥C F V := basisOfLinearIndependentOfCardEqFinrank' _ hC_li hC_fcard
  have hb_coe : ∀ i : ↥C, b i = i.1 :=
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hC_li hC_fcard)
  have hrange : Set.range b = (C : Set V) := by ext x; simp [hb_coe]
  rw [← hrange]
  exact isOrthogonalSet_sdiff_range_basis hBsymm hS b (hrange.trans_subset hCS) fun i j hij ↦ by
    dsimp only; rw [hb_coe, hb_coe]
    exact (isOrthogonalSet_iff.mp hCorth).2 i.2 j.2 (Subtype.coe_ne_coe.mpr hij)

/-- Sharp Ramsey upper bound on a $(3, 2)$-orthogonal subset $D \subseteq V$ of
non-self-orthogonal vectors: $|D| \le \max(2 n, R(3, n) - 1)$ where $n = \dim_F(V)$. -/
theorem card_le_max_two_mul_ramsey_of_anisotropic {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {D : Finset V}
    (hD : IsKLOrthogonal B 3 2 (D : Set V)) (hani : ∀ x ∈ D, B x x ≠ 0) :
    D.card ≤
      max (2 * Module.finrank F V) (SimpleGraph.cliqueRamsey 3 (Module.finrank F V) - 1) := by
  classical
  rcases eq_or_ne (Module.finrank F V) 0 with hn0 | hn0
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hn0
    have hDempty : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (isKLOrthogonal_iff.mp hD).1 x hx (Subsingleton.elim x 0)
    simp [hDempty]
  · by_cases hex : ∃ C : Finset V, C ⊆ D ∧ IsOrthogonalSet B (C : Set V) ∧
        C.card = Module.finrank F V
    · obtain ⟨C, hCD, hCorth, hCcard⟩ := hex
      have hsdiff_orth : IsOrthogonalSet B ((D \ C : Finset V) : Set V) := by
        rw [Finset.coe_sdiff]
        exact isOrthogonalSet_sdiff_of_card_eq_finrank hBsymm hD (Finset.coe_subset.mpr hCD)
          hCorth (fun x hx ↦ hani x (hCD hx)) hCcard
      have hsdiff_le : (D \ C).card ≤ Module.finrank F V :=
        card_le_finrank_of_isOrthogonalSet_of_anisotropic (isOrthogonalSet_iff.mp hsdiff_orth).2
          (fun x hx ↦ hani x (Finset.sdiff_subset hx))
      have hsum : D.card = (D \ C).card + C.card := (Finset.card_sdiff_add_card_eq_card hCD).symm
      exact le_max_of_le_left (by omega)
    · push Not at hex
      have hlt : ∀ U : Finset V, U ⊆ D → IsOrthogonalSet B (U : Set V) →
          U.card < Module.finrank F V := fun U hUD hUorth ↦ by
        by_contra! hnU
        obtain ⟨C, hCU, hCcard⟩ := Finset.exists_subset_card_eq hnU
        exact hex C (hCU.trans hUD) (hUorth.mono (Finset.coe_subset.mpr hCU)) hCcard
      have hR := card_lt_cliqueRamsey_of_isKLOrthogonal hBsymm hD hlt
      exact le_max_of_le_right (by omega)

/-- Explicit piecewise upper bound on a $(3, 2)$-orthogonal subset $D \subseteq V$ of
non-self-orthogonal vectors: $|D| \le 2 n$ for $0 \le n \le 4$ and $|D| \le n(n + 1)/2 - 1$ for
$n \ge 5$, where $n = \dim_F(V)$. -/
theorem card_le_piecewise_of_anisotropic {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {D : Finset V}
    (hD : IsKLOrthogonal B 3 2 (D : Set V)) (hani : ∀ x ∈ D, B x x ≠ 0) :
    D.card ≤
      if Module.finrank F V ≤ 4 then 2 * Module.finrank F V
      else Module.finrank F V * (Module.finrank F V + 1) / 2 - 1 := by
  have hmax := card_le_max_two_mul_ramsey_of_anisotropic hBsymm hD hani
  obtain ⟨n, hn_eq⟩ : ∃ n, Module.finrank F V = n := ⟨_, rfl⟩
  rw [hn_eq] at hmax ⊢
  by_cases hn4 : n ≤ 4
  · simp only [hn4, ↓reduceIte]
    match n with
    | 0 =>
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hn_eq
      have hDempty : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (isKLOrthogonal_iff.mp hD).1 x hx (Subsingleton.elim x 0)
      simp [hDempty]
    | 1 =>
      have hbin : SimpleGraph.cliqueRamsey 3 1 ≤ 1 :=
        SimpleGraph.cliqueRamsey_le_choose (by omega) (by omega)
      omega
    | 2 =>
      have hbin : SimpleGraph.cliqueRamsey 3 2 ≤ 3 :=
        SimpleGraph.cliqueRamsey_le_choose (by omega) (by omega)
      omega
    | 3 => have h3 := SimpleGraph.cliqueRamsey_three_three; omega
    | 4 => have h4 := SimpleGraph.cliqueRamsey_three_four; omega
  · simp only [hn4, ↓reduceIte]
    have hbin := SimpleGraph.cliqueRamsey_le_choose (s := 3) (t := n) (by omega) (by omega)
    have hch : (3 + n - 2).choose (3 - 1) = n * (n + 1) / 2 := by
      rw [show 3 + n - 2 = n + 1 by omega, show 3 - 1 = 2 by omega, Nat.choose_two_right]
      simp [mul_comm]
    rw [hch] at hbin
    have hmul : 6 * n ≤ n * (n + 1) := by
      simpa [mul_comm] using Nat.mul_le_mul_left n (show 6 ≤ n + 1 by omega)
    omega

/-- Coordinate specialization of `card_le_piecewise_of_anisotropic` to $F^n$. -/
theorem card_le_piecewise_of_anisotropic_pi {F : Type*} [Field F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) {D : Finset (Fin n → F)}
    (hD : IsKLOrthogonal B 3 2 (D : Set (Fin n → F))) (hani : ∀ x ∈ D, B x x ≠ 0) :
    D.card ≤ if n ≤ 4 then 2 * n else n * (n + 1) / 2 - 1 := by
  simpa [Module.finrank_fin_fun] using card_le_piecewise_of_anisotropic hBsymm hD hani

/-- Piecewise polynomial upper bound specialized to `nonSelfOrthSubset B S` of any
$(3, 2)$-orthogonal set $S$. -/
theorem card_nonSelfOrthSubset_le_piecewise {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    (nonSelfOrthSubset B S).card ≤
      if Module.finrank F V ≤ 4 then 2 * Module.finrank F V
      else Module.finrank F V * (Module.finrank F V + 1) / 2 - 1 :=
  card_le_piecewise_of_anisotropic hBsymm
    (hS.mono fun _ hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1)
    (fun _ hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).2)

end OrthogonalBasisAndRamsey

/-! ### Collinear-non-orthogonality bound (``) -/

section AhmadiMohammadiLemma

private lemma exists_smul_eq_of_not_linearIndependent_pair {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {x y : V} (hx : x ≠ 0)
    (hdep : ¬ LinearIndependent F ![x, y]) : ∃ c : F, y = c • x := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨g, hg0, i, hgi⟩ := hdep; rw [Fin.sum_univ_two] at hg0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg0
  by_cases hg1 : g 1 = 0
  · rw [hg1, zero_smul, add_zero] at hg0
    have hg0_ne : g 0 ≠ 0 := by fin_cases i <;> [exact hgi; exact absurd hg1 hgi]
    exact absurd ((smul_eq_zero.mp hg0).resolve_left hg0_ne) hx
  · refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    calc y = (g 1)⁻¹ • (g 1 • y) := by rw [inv_smul_smul₀ hg1]
      _ = (g 1)⁻¹ • (-(g 0 • x)) := by rw [eq_neg_of_add_eq_zero_right hg0]
      _ = (-(g 1)⁻¹ * g 0) • x := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]

private lemma linearIndependent_pair_of_span_singleton_ne {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hspan : (F ∙ x) ≠ (F ∙ y)) : LinearIndependent F ![x, y] := by
  by_contra hdep
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_not_linearIndependent_pair hx hdep
  have hc : c ≠ 0 := fun hc0 ↦ hy (by simp [hc0])
  apply hspan; apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹, by rw [inv_smul_smul₀ hc]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- If $S$ is a $(3, 2)$-orthogonal subset of a finite-dimensional vector space $V$ over a finite
field $F$ in which every linearly independent pair of vectors is mutually orthogonal, then
$|S| \le \mathcal{S}_{2, 2}(B) + \dim_F(V)$. -/
theorem card_le_maxKLOrthogonalCard_two_two_add_finrank {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V} {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V))
    (hli : ∀ v ∈ S, ∀ w ∈ S, LinearIndependent F ![v, w] → B v w = 0) :
    S.card ≤ maxKLOrthogonalCard B 2 2 + Module.finrank F V := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  obtain ⟨hne0, hkl⟩ := isKLOrthogonal_iff.mp hS
  let D : Finset V := nonSelfOrthSubset B S
  let lineOf : V → Submodule F V := fun x ↦ F ∙ x
  let Lines : Finset (Submodule F V) := D.image lineOf
  have hfiber_le : ∀ L ∈ Lines, (D.filter fun x ↦ lineOf x = L).card ≤ 2 := fun L hL ↦ by
    obtain ⟨x₀, hx₀D, rfl⟩ := Finset.mem_image.mp hL
    have hx₀_ani : B x₀ x₀ ≠ 0 := (mem_nonSelfOrthSubset_iff.mp hx₀D).2
    by_contra! hgt2
    obtain ⟨T, hTf, hTcard⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (D.filter fun x ↦ lineOf x = lineOf x₀).card by omega)
    have hTS : (T : Set V) ⊆ (S : Set V) := fun z hz ↦
      (mem_nonSelfOrthSubset_iff.mp (Finset.mem_filter.mp (hTf hz)).1).1
    obtain ⟨U, hUT, hUcard, hUpair⟩ := hkl T hTS hTcard
    obtain ⟨u, w, huw, hUeq⟩ := Finset.card_eq_two.mp hUcard
    have huU : u ∈ U := by simp [hUeq]
    have hwU : w ∈ U := by simp [hUeq]
    have hu_f := Finset.mem_filter.mp (hTf (hUT huU))
    have hw_f := Finset.mem_filter.mp (hTf (hUT hwU))
    have hu_mem : u ∈ F ∙ x₀ := by
      change u ∈ lineOf x₀; rw [← hu_f.2]; exact Submodule.mem_span_singleton_self u
    have hw_mem : w ∈ F ∙ x₀ := by
      change w ∈ lineOf x₀; rw [← hw_f.2]; exact Submodule.mem_span_singleton_self w
    obtain ⟨cu, rfl⟩ := Submodule.mem_span_singleton.mp hu_mem
    obtain ⟨cw, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
    have hcu : cu ≠ 0 := fun h0 ↦ hne0 _ (hTS (hUT huU)) (by simp [h0])
    have hcw : cw ≠ 0 := fun h0 ↦ hne0 _ (hTS (hUT hwU)) (by simp [h0])
    have hBuw : B (cu • x₀) (cw • x₀) = 0 := hUpair huU hwU huw
    simp only [BilinForm.smul_left, BilinForm.smul_right] at hBuw
    exact mul_ne_zero hcw (mul_ne_zero hcu hx₀_ani) hBuw
  have hD_card : D.card ≤ 2 * Lines.card := by
    rw [Finset.card_eq_sum_card_image lineOf D]
    exact (Finset.sum_le_sum hfiber_le).trans_eq (by simp [mul_comm])
  let rep : ↥Lines → V := fun L ↦ (Finset.mem_image.mp L.2).choose
  have hrep_mem : ∀ L : ↥Lines, rep L ∈ D := fun L ↦ (Finset.mem_image.mp L.2).choose_spec.1
  have hrep_line : ∀ L : ↥Lines, lineOf (rep L) = L.1 := fun L ↦
    (Finset.mem_image.mp L.2).choose_spec.2
  have hrep_inj : Function.Injective rep := fun L₁ L₂ h ↦
    Subtype.ext (by rw [← hrep_line L₁, ← hrep_line L₂, h])
  let Reps : Finset V := Finset.univ.image rep
  have hReps_card : Reps.card = Lines.card := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
  have hReps_sub_D : Reps ⊆ D := fun x hx ↦ by
    obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hx; exact hrep_mem L
  have hReps_pair : (Reps : Set V).Pairwise fun x y ↦ B x y = 0 := fun x hx y hy hxy ↦ by
    obtain ⟨L₁, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨L₂, -, rfl⟩ := Finset.mem_image.mp hy
    have hLne : lineOf (rep L₁) ≠ lineOf (rep L₂) := by
      rw [hrep_line, hrep_line]; exact fun h ↦ hxy (congr_arg rep (Subtype.ext h))
    have hxS : rep L₁ ∈ S := (mem_nonSelfOrthSubset_iff.mp (hrep_mem L₁)).1
    have hyS : rep L₂ ∈ S := (mem_nonSelfOrthSubset_iff.mp (hrep_mem L₂)).1
    exact hli _ hxS _ hyS
      (linearIndependent_pair_of_span_singleton_ne (hne0 _ hxS) (hne0 _ hyS) hLne)
  have hLines_le : Lines.card ≤ Module.finrank F V := hReps_card ▸
    card_le_finrank_of_isOrthogonalSet_of_anisotropic hReps_pair fun x hx ↦
      (mem_nonSelfOrthSubset_iff.mp (hReps_sub_D hx)).2
  let U : Finset V := (S \ D) ∪ Reps
  have hDS : D ⊆ S := fun x hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1
  have hdisj_U : Disjoint (S \ D) Reps :=
    Finset.disjoint_left.mpr fun x hxSD hxR ↦ (Finset.mem_sdiff.mp hxSD).2 (hReps_sub_D hxR)
  have hUS : U ⊆ S := Finset.union_subset Finset.sdiff_subset (hReps_sub_D.trans hDS)
  have hU_orth : IsOrthogonalSet B (U : Set V) := by
    refine isOrthogonalSet_iff.mpr ⟨fun x hx ↦ hne0 x (hUS hx), fun x hx y hy hxy ↦ ?_⟩
    by_cases hL : lineOf x ≠ lineOf y
    · exact hli x (hUS hx) y (hUS hy)
        (linearIndependent_pair_of_span_singleton_ne (hne0 x (hUS hx)) (hne0 y (hUS hy)) hL)
    · push Not at hL
      have hy_mem : y ∈ F ∙ x := by
        change y ∈ lineOf x; rw [hL]; exact Submodule.mem_span_singleton_self y
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_mem
      have hc : c ≠ 0 := fun h0 ↦ hne0 _ (hUS hy) (by simp [h0])
      simp only [U, Finset.coe_union, Set.mem_union, SetLike.mem_coe] at hx hy
      rcases hx with hxSD | hxR
      · have hxx : B x x = 0 := by
          by_contra hne
          exact (Finset.mem_sdiff.mp hxSD).2
            (mem_nonSelfOrthSubset_iff.mpr ⟨(Finset.mem_sdiff.mp hxSD).1, hne⟩)
        simp [hxx]
      · rcases hy with hySD | hyR
        · have hyy : B (c • x) (c • x) = 0 := by
            by_contra hne
            exact (Finset.mem_sdiff.mp hySD).2
              (mem_nonSelfOrthSubset_iff.mpr ⟨(Finset.mem_sdiff.mp hySD).1, hne⟩)
          simp only [map_smul, smul_eq_mul] at hyy ⊢
          simp [(mul_eq_zero.mp ((mul_eq_zero.mp hyy).resolve_left hc)).resolve_left hc]
        · exact hReps_pair hxR hyR hxy
  have hU_le : U.card ≤ maxKLOrthogonalCard B 2 2 :=
    card_le_maxKLOrthogonalCard (isKLOrthogonal_two_two_iff.mpr hU_orth)
  have hU_card : U.card = (S \ D).card + Lines.card := by
    rw [Finset.card_union_of_disjoint hdisj_U, hReps_card]
  have hS_card : S.card = (S \ D).card + D.card := (Finset.card_sdiff_add_card_eq_card hDS).symm
  omega

/-- Coordinate specialization of `card_le_maxKLOrthogonalCard_two_two_add_finrank` to $F^n$. -/
theorem card_le_maxKLOrthogonalCard_two_two_add_pi {F : Type*} [Field F] [Finite F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F)))
    (hli : ∀ v ∈ S, ∀ w ∈ S, LinearIndependent F ![v, w] → B v w = 0) :
    S.card ≤ maxKLOrthogonalCard B 2 2 + n := by
  simpa [Module.finrank_fin_fun] using card_le_maxKLOrthogonalCard_two_two_add_finrank hS hli

end AhmadiMohammadiLemma

/-! ### Pair decomposition and the $3 q^{\lfloor n / 2 \rfloor}$ bound (``) -/

section FirstDecompositionAndAMBound

/-- Membership form of $S = S_{\bm{x}} \cup S_{\bm{y}} \cup S_{\bm{x}\bm{y}} \cup \{x, y\}$. -/
theorem mem_firstDecomp_iff {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (z : V) :
    z ∈ S ↔ z ∈ nonOrthNeigh B S x ∨ z ∈ nonOrthNeigh B S y ∨
      z ∈ pairOrthSubset B S x y ∨ z = x ∨ z = y := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_cases hzx : z = x; · exact Or.inr (Or.inr (Or.inr (Or.inl hzx)))
    by_cases hzy : z = y; · exact Or.inr (Or.inr (Or.inr (Or.inr hzy)))
    by_cases hBzx : B z x ≠ 0; · exact Or.inl (mem_nonOrthNeigh_iff.mpr ⟨hz, hzx, hBzx⟩)
    push Not at hBzx
    by_cases hBzy : B z y ≠ 0; · exact Or.inr (Or.inl (mem_nonOrthNeigh_iff.mpr ⟨hz, hzy, hBzy⟩))
    push Not at hBzy
    exact Or.inr (Or.inr (Or.inl (mem_pairOrthSubset_iff.mpr ⟨hz, hBzx, hBzy⟩)))
  · rintro (hz | hz | hz | rfl | rfl)
    exacts [(mem_nonOrthNeigh_iff.mp hz).1, (mem_nonOrthNeigh_iff.mp hz).1,
      (mem_pairOrthSubset_iff.mp hz).1, hx, hy]

/-- Set equality $S = S_{\bm{x}} \cup S_{\bm{y}} \cup S_{\bm{x}\bm{y}} \cup \{x, y\}$. -/
theorem coe_eq_firstDecomp {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    (S : Set V) = (nonOrthNeigh B S x : Set V) ∪ (nonOrthNeigh B S y : Set V) ∪
      (pairOrthSubset B S x y : Set V) ∪ ({x, y} : Set V) := by
  ext z; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [mem_firstDecomp_iff B hx hy z]; tauto

/-- Cardinality bound $|S| \le |S_{\bm{x}}| + |S_{\bm{y}}| + |S_{\bm{x}\bm{y}}| + 2$. -/
theorem card_le_firstDecomp {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    S.card ≤ (nonOrthNeigh B S x).card + (nonOrthNeigh B S y).card +
      (pairOrthSubset B S x y).card + 2 := by
  classical
  have hsub : S ⊆ nonOrthNeigh B S x ∪ nonOrthNeigh B S y ∪ pairOrthSubset B S x y ∪ {x, y} := by
    intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have h := (mem_firstDecomp_iff B hx hy z).mp hz; tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (nonOrthNeigh B S x ∪ nonOrthNeigh B S y ∪ pairOrthSubset B S x y) ({x, y} : Finset V)
  have h3 := Finset.card_union_le (nonOrthNeigh B S x ∪ nonOrthNeigh B S y)
    (pairOrthSubset B S x y)
  have h4 := Finset.card_union_le (nonOrthNeigh B S x) (nonOrthNeigh B S y)
  have h5 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

/-- Membership form of $S = S_{\bm{x}} \cup S_{\bm{y}} \cup S_{\bm{x}\bm{y}}$ when $x \neq y$ and
$B(x, y) \neq 0$. -/
theorem mem_firstDecomp_of_ne_zero_iff {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hBxy : B x y ≠ 0) (z : V) :
    z ∈ S ↔ z ∈ nonOrthNeigh B S x ∨ z ∈ nonOrthNeigh B S y ∨ z ∈ pairOrthSubset B S x y := by
  rw [mem_firstDecomp_iff B hx hy z]
  have hx_in : x ∈ nonOrthNeigh B S y := mem_nonOrthNeigh_iff.mpr ⟨hx, hxy, hBxy⟩
  have hy_in : y ∈ nonOrthNeigh B S x :=
    mem_nonOrthNeigh_iff.mpr ⟨hy, hxy.symm, by rwa [hBsymm.eq]⟩
  exact ⟨by rintro (hz | hz | hz | rfl | rfl)
            exacts [Or.inl hz, Or.inr (Or.inl hz), Or.inr (Or.inr hz), Or.inr (Or.inl hx_in),
              Or.inl hy_in], by tauto⟩

/-- Set equality $S = S_{\bm{x}} \cup S_{\bm{y}} \cup S_{\bm{x}\bm{y}}$ when $x \neq y$ and
$B(x, y) \neq 0$. -/
theorem coe_eq_firstDecomp_of_ne_zero {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hBxy : B x y ≠ 0) :
    (S : Set V) = (nonOrthNeigh B S x : Set V) ∪ (nonOrthNeigh B S y : Set V) ∪
      (pairOrthSubset B S x y : Set V) := by
  ext z; simp only [Set.mem_union, SetLike.mem_coe]
  rw [mem_firstDecomp_of_ne_zero_iff hBsymm hx hy hxy hBxy z]; tauto

/-- Cardinality bound $|S| \le |S_{\bm{x}}| + |S_{\bm{y}}| + |S_{\bm{x}\bm{y}}|$ when $x \neq y$
and $B(x, y) \neq 0$. -/
theorem card_le_firstDecomp_of_ne_zero {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hBxy : B x y ≠ 0) :
    S.card ≤ (nonOrthNeigh B S x).card + (nonOrthNeigh B S y).card +
      (pairOrthSubset B S x y).card := by
  classical
  have hsub : S ⊆ nonOrthNeigh B S x ∪ nonOrthNeigh B S y ∪ pairOrthSubset B S x y := by
    intro z hz; simp only [Finset.mem_union]
    have h := (mem_firstDecomp_of_ne_zero_iff hBsymm hx hy hxy hBxy z).mp hz; tauto
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (nonOrthNeigh B S x ∪ nonOrthNeigh B S y)
    (pairOrthSubset B S x y)
  have h3 := Finset.card_union_le (nonOrthNeigh B S x) (nonOrthNeigh B S y)
  omega

/-- Lifting `pairOrthSubset B S x y` into $\{x, y\}^\perp$, preserving cardinality and
$(k, l)$-orthogonality under `B.restrict`. -/
theorem exists_finset_subsetOrthogonal_of_pairOrthSubset {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] (B : BilinForm F V) (S : Finset V) (x y : V) :
    ∃ S' : Finset (subsetOrthogonal B ({x, y} : Set V)),
      S'.card = (pairOrthSubset B S x y).card ∧
      S'.map (Function.Embedding.subtype _) = pairOrthSubset B S x y ∧
      ∀ {k l : ℕ}, IsKLOrthogonal B k l (S : Set V) →
        IsKLOrthogonal (B.restrict (subsetOrthogonal B ({x, y} : Set V))) k l
          (S' : Set (subsetOrthogonal B ({x, y} : Set V))) := by
  let U := subsetOrthogonal B ({x, y} : Set V)
  have hmemU : ∀ z : ↥(pairOrthSubset B S x y), z.1 ∈ U := fun z ↦ by
    obtain ⟨-, hzx, hzy⟩ := mem_pairOrthSubset_iff.mp z.2
    rw [mem_subsetOrthogonal_iff]; rintro w (rfl | rfl) <;> assumption
  let emb : ↥(pairOrthSubset B S x y) ↪ U :=
    ⟨fun z ↦ ⟨z.1, hmemU z⟩, fun z₁ z₂ h ↦ Subtype.ext (congr_arg (Subtype.val : U → V) h)⟩
  let S' : Finset U := (pairOrthSubset B S x y).attach.map emb
  have hmap : S'.map (Function.Embedding.subtype _) = pairOrthSubset B S x y := by
    ext v; simp only [S', emb, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.subtype_apply]
    exact ⟨by rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact z.2,
      fun hv ↦ ⟨⟨v, hmemU ⟨v, hv⟩⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩⟩
  refine ⟨S', by simp [S'], hmap, fun {k l} hS ↦ ?_⟩
  classical
  obtain ⟨hne0, hkl⟩ := isKLOrthogonal_iff.mp hS
  refine isKLOrthogonal_iff.mpr ⟨fun u hu hu0 ↦ ?_, fun T hTS' hTcard ↦ ?_⟩
  · have hu_map : u.1 ∈ pairOrthSubset B S x y := hmap ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩
    exact hne0 u.1 (mem_pairOrthSubset_iff.mp hu_map).1 (congr_arg Subtype.val hu0)
  · let T_V : Finset V := T.map (Function.Embedding.subtype _)
    have hT_sub : (T_V : Set V) ⊆ (S : Set V) := fun v hv ↦ by
      obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hv
      exact (mem_pairOrthSubset_iff.mp (hmap ▸ Finset.mem_map.mpr ⟨u, hTS' huT, rfl⟩)).1
    obtain ⟨W_V, hWT, hWcard, hWpair⟩ := hkl T_V hT_sub (by simp [T_V, hTcard])
    let W : Finset U := T.filter fun u ↦ u.1 ∈ W_V
    have hW_map : W.map (Function.Embedding.subtype _) = W_V := by
      ext v; simp only [W, Finset.mem_map, Finset.mem_filter, Function.Embedding.subtype_apply]
      exact ⟨by rintro ⟨_, ⟨-, huW⟩, rfl⟩; exact huW, fun hvW ↦ by
        obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp (hWT hvW); exact ⟨u, ⟨huT, hvW⟩, rfl⟩⟩
    refine ⟨W, Finset.filter_subset _ T, by
      rw [← Finset.card_map (Function.Embedding.subtype _), hW_map, hWcard],
      fun u₁ hu₁ u₂ hu₂ hu12 ↦ hWpair (Finset.mem_filter.mp hu₁).2
        (Finset.mem_filter.mp hu₂).2 (Subtype.coe_ne_coe.mpr hu12)⟩

private lemma linearIndependent_pair_of_apply_ne_zero_of_self_eq_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} {x y : V} (hxy : B x y ≠ 0)
    (hself : B x x = 0 ∨ B y y = 0) : LinearIndependent F ![x, y] := by
  have hx : x ≠ 0 := fun h0 ↦ hxy (by simp [h0])
  by_contra hdep
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_not_linearIndependent_pair hx hdep
  rcases hself with hxx | hyy
  · exact hxy (by simp [hxx])
  · have hc : c ≠ 0 := fun hc0 ↦ hxy (by simp [hc0])
    simp only [map_smul, smul_eq_mul] at hyy
    exact hxy (by simp [(mul_eq_zero.mp ((mul_eq_zero.mp hyy).resolve_left hc)).resolve_left hc])

private lemma maxKLOrthogonalCard_two_two_le_pow_half {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    maxKLOrthogonalCard B 2 2 ≤ Fintype.card F ^ (Module.finrank F V / 2) := by
  classical
  have hchar : ringChar F ≠ 2 := fun hc ↦ by
    have hev := FiniteField.even_card_of_char_two hc; obtain ⟨k, hk⟩ := hq; omega
  obtain ⟨γ, hγ⟩ := FiniteField.exists_nonsquare hchar
  have hq3 : 3 ≤ Fintype.card F := by
    have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card; obtain ⟨k, hk⟩ := hq; omega
  obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, -⟩ := exists_isometryEquiv_pi_of_finrank_eq rfl B
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv e 2 2,
    maxKLOrthogonalCard_two_two_eq hγ hn (hB'symm hBsymm) (hB'nd hBnd)]
  rcases Nat.even_or_odd (Module.finrank F V) with hev | hod
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hev)]
    split_ifs
    · omega
    · have hk1 : Module.finrank F V / 2 = (Module.finrank F V / 2 - 1) + 1 := by omega
      have hpos : 1 ≤ Fintype.card F ^ (Module.finrank F V / 2 - 1) :=
        Nat.one_le_pow _ _ (by omega)
      have hmul : 3 * Fintype.card F ^ (Module.finrank F V / 2 - 1) ≤
          Fintype.card F ^ (Module.finrank F V / 2) := by
        rw [hk1, pow_succ']; exact Nat.mul_le_mul_right _ hq3
      omega
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hod h]
    have hdiv : (Module.finrank F V - 1) / 2 = Module.finrank F V / 2 := by
      obtain ⟨k, hk⟩ := hod; omega
    rw [hdiv]

private lemma finrank_le_pow_half {q : ℕ} (hq3 : 3 ≤ q) :
    ∀ n : ℕ, 2 ≤ n → n ≤ q ^ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2
    by_cases hn4 : n < 4
    · rw [show n / 2 = 1 by omega, pow_one]; omega
    · have hprev := ih (n - 2) (by omega) (by omega)
      have hpos : 1 ≤ q ^ ((n - 2) / 2) := Nat.one_le_pow _ q (by omega)
      have hmul : 3 * q ^ ((n - 2) / 2) ≤ q ^ (n / 2) := by
        rw [show n / 2 = (n - 2) / 2 + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hq3
      omega

private lemma pow_sub_one_add_codim_le {q n : ℕ} (hq3 : 3 ≤ q) :
    ∀ {d d_max : ℕ}, d ≤ d_max → 2 * d_max ≤ n →
      (q ^ d - 1) + (n - 2 * d) ≤ (q ^ d_max - 1) + (n - 2 * d_max) := by
  intro d d_max hle h2max
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have h1 : 1 ≤ q ^ (d + k) := Nat.one_le_pow (d + k) q (by omega)
    have h2 : 3 * q ^ (d + k) ≤ q * q ^ (d + k) := Nat.mul_le_mul_right (q ^ (d + k)) hq3
    have h3 : q ^ (d + (k + 1)) = q * q ^ (d + k) := by rw [← add_assoc, pow_succ']
    omega

private lemma card_nonOrthNeigh_le_of_dim_selfOrthSpan_le {F V : Type*} [Field F] [Fintype F]
    (hq3 : 3 ≤ Fintype.card F) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V))
    {s : V} (hs : s ∈ S)
    (hdim : Module.finrank F (selfOrthSpan B S s) ≤ Module.finrank F V / 2 - 1) :
    (nonOrthNeigh B S s).card ≤ Fintype.card F ^ (Module.finrank F V / 2 - 1) + 2 := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype (selfOrthSpan B S s) := Fintype.ofFinite _
  obtain ⟨-, -, -, -, -, h2dim⟩ := nonOrthNeigh_structure hBsymm hBnd hS hs
  have hR_le : (selfOrthNeigh B S s).card ≤
      Fintype.card F ^ Module.finrank F (selfOrthSpan B S s) - 1 := by
    have hmemW : ∀ r : ↥(selfOrthNeigh B S s), r.1 ∈ selfOrthSpan B S s := fun r ↦ by
      rw [selfOrthSpan_def]; exact Submodule.subset_span r.2
    let emb : ↥(selfOrthNeigh B S s) ↪ ↥(selfOrthSpan B S s) :=
      ⟨fun r ↦ ⟨r.1, hmemW r⟩,
        fun r₁ r₂ h ↦ Subtype.ext (congr_arg (Subtype.val : ↥(selfOrthSpan B S s) → V) h)⟩
    let R' : Finset ↥(selfOrthSpan B S s) := (selfOrthNeigh B S s).attach.map emb
    have hsub_er : R' ⊆ Finset.univ.erase 0 := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun h ↦ by
        obtain ⟨r, -, hr0⟩ := Finset.mem_map.mp (h ▸ hu)
        exact (isKLOrthogonal_iff.mp hS).1 r.1 (mem_selfOrthNeigh_iff.mp r.2).1
          (congr_arg Subtype.val hr0), Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub_er
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F)] at hle
    simpa [R'] using hle
  have hadd := card_nonOrthNeigh_eq_add B S s
  have hstep2 := pow_sub_one_add_codim_le (n := Module.finrank F V) hq3 hdim (by omega)
  have hqpos : 1 ≤ Fintype.card F ^ (Module.finrank F V / 2 - 1) :=
    Nat.one_le_pow _ _ (by omega)
  omega

private lemma dim_selfOrthSpan_le_pred_of_orth_pair {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V))
    {s y w : V} (hs : s ∈ S) (hyS : y ∈ S) (hwS : w ∈ S) (hyy : B y y ≠ 0) (hww : B w w ≠ 0)
    (hwy : B w y = 0) (h_orth : ∀ z ∈ selfOrthNeigh B S s, B z y = 0 ∧ B z w = 0) :
    2 ≤ Module.finrank F V ∧
      Module.finrank F (selfOrthSpan B S s) ≤ Module.finrank F V / 2 - 1 := by
  classical
  have hyw_ne : y ≠ w := fun h ↦ hyy (h ▸ hwy)
  have hne0 := (isKLOrthogonal_iff.mp hS).1
  let A : Finset V := selfOrthNeigh B S s ∪ {y, w}
  have hR_pair := (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hs)).2
  have hA_orth : IsOrthogonalSet B (A : Set V) := by
    refine isOrthogonalSet_iff.mpr ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ ha12 ↦ ?_⟩
    · simp only [A, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with haR | rfl | rfl
      exacts [hne0 a (mem_selfOrthNeigh_iff.mp haR).1, hne0 a hyS, hne0 a hwS]
    · simp only [A, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂
      rcases ha₁ with h1 | rfl | rfl <;> rcases ha₂ with h2 | rfl | rfl
      exacts [hR_pair (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl h1))
          (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl h2)) ha12,
        (h_orth a₁ h1).1, (h_orth a₁ h1).2, (hBsymm.eq a₁ a₂).trans (h_orth a₂ h2).1,
        (ha12 rfl).elim, (hBsymm.eq a₁ a₂).trans hwy, (hBsymm.eq a₁ a₂).trans (h_orth a₂ h2).2,
        hwy, (ha12 rfl).elim]
  have hstruct := orthogonalSet_span_structure hBnd hA_orth
  have hset_self : {z : V | z ∈ A ∧ B z z = 0} = (selfOrthNeigh B S s : Set V) := by
    ext z
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, SetLike.mem_coe]
    exact ⟨by rintro ⟨hzR | rfl | rfl, hz0⟩; exacts [hzR, (hyy hz0).elim, (hww hz0).elim],
      fun hzR ↦ ⟨Or.inl hzR, (mem_selfOrthNeigh_iff.mp hzR).2.2.2⟩⟩
  have hT_eq : nonSelfOrthSubset B A = {y, w} := by
    ext z; simp only [mem_nonSelfOrthSubset_iff, A, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨by rintro ⟨hzR | rfl | rfl, hzne⟩
              exacts [(hzne (mem_selfOrthNeigh_iff.mp hzR).2.2.2).elim, Or.inl rfl, Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨Or.inr (Or.inl rfl), hyy⟩, ⟨Or.inr (Or.inr rfl), hww⟩]⟩
  dsimp only at hstruct
  rw [hset_self, ← selfOrthSpan_def, hT_eq, Finset.card_pair hyw_ne] at hstruct
  have h2dim := hstruct.2.2.2.2.2.2
  exact ⟨by omega, by omega⟩

private lemma card_nonOrthNeigh_le_pred_of_empty_selfOrth {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s u₁ u₂ : V} (hs : s ∈ S) (hu₁S : u₁ ∈ S)
    (hu₂S : u₂ ∈ S) (hu12 : u₁ ≠ u₂) (hBu12 : B u₁ u₂ ≠ 0) (hBu₁s : B u₁ s = 0)
    (hBu₂s : B u₂ s = 0) (hdim0 : Module.finrank F (selfOrthSpan B S s) = 0) :
    (nonOrthNeigh B S s).card ≤ Module.finrank F V - 1 := by
  have hbot : selfOrthSpan B S s = ⊥ := Submodule.finrank_eq_zero.mp hdim0
  have hR_empty : selfOrthNeigh B S s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    have hz_mem : z ∈ selfOrthSpan B S s := selfOrthSpan_def B S s ▸ Submodule.subset_span hz
    rw [hbot, Submodule.mem_bot] at hz_mem
    exact (isKLOrthogonal_iff.mp hS).1 z (mem_selfOrthNeigh_iff.mp hz).1 hz_mem
  have hani_Ns : ∀ z ∈ nonOrthNeigh B S s, B z z ≠ 0 := fun z hz ↦ by
    rcases mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mp hz with hzR | hzT
    exacts [by simp [hR_empty] at hzR, (mem_nonSelfOrthNeigh_iff.mp hzT).2.2.2]
  have horth_Ns := isOrthogonalSet_nonOrthNeigh hBsymm hS hs
  have hle_n := card_le_finrank_of_isOrthogonalSet_of_anisotropic
    (isOrthogonalSet_iff.mp horth_Ns).2 hani_Ns
  by_contra! hgt
  have hsdiff := isOrthogonalSet_sdiff_of_card_eq_finrank hBsymm hS
    (fun _ hz ↦ (mem_nonOrthNeigh_iff.mp hz).1) horth_Ns hani_Ns (by omega)
  exact hBu12 ((isOrthogonalSet_iff.mp hsdiff).2
    ⟨hu₁S, fun h ↦ (mem_nonOrthNeigh_iff.mp h).2.2 hBu₁s⟩
    ⟨hu₂S, fun h ↦ (mem_nonOrthNeigh_iff.mp h).2.2 hBu₂s⟩ hu12)

private lemma ne_of_linearIndependent_pair {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : V} (hab : LinearIndependent F ![a, b]) : a ≠ b :=
  fun h ↦ one_ne_zero
    (Fintype.linearIndependent_iff.mp hab ![1, -1] (by rw [Fin.sum_univ_two]; simp [h]) 0)

private lemma card_le_three_mul_pow_aux {F : Type u} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    ∀ (n : ℕ) {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n → ∀ {B : BilinForm F V}, B.IsSymm → B.Nondegenerate →
      ∀ {S : Finset V}, IsKLOrthogonal B 3 2 (S : Set V) →
      S.card ≤ 3 * Fintype.card F ^ (n / 2) := by
  have hq3 : 3 ≤ Fintype.card F := by
    have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card; obtain ⟨k, hk⟩ := hq; omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn B hBsymm hBnd S hS
    classical
    have _ : Finite V := Module.finite_of_finite F
    by_cases hn2 : n < 2
    · match n with
      | 0 =>
        have hsub : Subsingleton V := Module.finrank_zero_iff.mp hn
        have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          (isKLOrthogonal_iff.mp hS).1 x hx (Subsingleton.elim x 0)
        simp [hSempty]
      | 1 =>
        have hani_S : ∀ x ∈ S, B x x ≠ 0 := fun x hx hxx ↦ by
          have hx0 : x ≠ 0 := (isKLOrthogonal_iff.mp hS).1 x hx
          have hspan_top : (F ∙ x) = ⊤ := Submodule.eq_top_of_finrank_eq
            (by rw [hn, finrank_span_singleton hx0])
          have hx_ker : x ∈ LinearMap.ker B := LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
              (hspan_top.symm ▸ Submodule.mem_top : y ∈ F ∙ x)
            simp [hxx]
          rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hBnd, Submodule.mem_bot] at hx_ker
          exact hx0 hx_ker
        have hle := card_le_piecewise_of_anisotropic hBsymm hS hani_S
        rw [hn] at hle; norm_num at hle ⊢; omega
    · push Not at hn2
      have hS22_le : maxKLOrthogonalCard B 2 2 ≤ Fintype.card F ^ (n / 2) :=
        hn ▸ maxKLOrthogonalCard_two_two_le_pow_half hq (hn ▸ hn2) hBsymm hBnd
      have hNeigh_le : ∀ {s : V}, s ∈ S →
          (nonOrthNeigh B S s).card ≤ Fintype.card F ^ (n / 2) := fun hs ↦
        (card_le_maxKLOrthogonalCard
          (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS hs))).trans
          hS22_le
      have hpair_bound : ∀ {a b : V}, LinearIndependent F ![a, b] →
          B a b ^ 2 ≠ B a a * B b b →
          (pairOrthSubset B S a b).card ≤
            if n < 4 then Fintype.card F else 3 * Fintype.card F ^ (n / 2 - 1) := by
        intro a b hab hdet
        obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hab hdet
        have hdimU : Module.finrank F (subsetOrthogonal B ({a, b} : Set V)) = n - 2 := by
          have h := finrank_subsetOrthogonal_pair hBsymm hBnd hab; omega
        obtain ⟨S', hS'_card, -, hS'_kl⟩ := exists_finset_subsetOrthogonal_of_pairOrthSubset B S a b
        have hS' := hS'_kl hS; rw [← hS'_card]
        by_cases hn4 : n < 4
        · simp only [hn4, ↓reduceIte]
          let _ : Fintype (subsetOrthogonal B ({a, b} : Set V)) := Fintype.ofFinite _
          have hle := Finset.card_le_card (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦
            (isKLOrthogonal_iff.mp hS').1 0 (h ▸ hu) rfl, Finset.mem_univ u⟩ :
            S' ⊆ Finset.univ.erase 0)
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
            Module.card_eq_pow_finrank (K := F), hdimU] at hle
          have hpow := Nat.pow_le_pow_right (show 1 ≤ Fintype.card F by omega)
            (show n - 2 ≤ 1 by omega)
          rw [pow_one] at hpow; omega
        · simp only [hn4, ↓reduceIte]
          have hih := ih (n - 2) (by omega) hdimU hsymmU hndU hS'
          rwa [show (n - 2) / 2 = n / 2 - 1 by omega] at hih
      have hfirst_case : ∀ {a b : V}, a ∈ S → b ∈ S → LinearIndependent F ![a, b] →
          B a b ≠ 0 → B a a = 0 ∨ B b b = 0 → S.card ≤ 3 * Fintype.card F ^ (n / 2) := by
        intro a b ha hb hab hBab hself
        have hdet : B a b ^ 2 ≠ B a a * B b b := hself.elim
          (fun h ↦ by rw [h, zero_mul]; exact pow_ne_zero 2 hBab)
          fun h ↦ by rw [h, mul_zero]; exact pow_ne_zero 2 hBab
        have hp := hpair_bound hab hdet
        have hSa := hNeigh_le ha; have hSb := hNeigh_le hb
        have hdec := card_le_firstDecomp_of_ne_zero hBsymm ha hb
          (ne_of_linearIndependent_pair hab) hBab
        by_cases hn4 : n < 4
        · simp only [hn4, ↓reduceIte] at hp
          rw [show n / 2 = 1 by omega, pow_one] at hSa hSb ⊢; omega
        · simp only [hn4, ↓reduceIte] at hp
          have hmul : 3 * Fintype.card F ^ (n / 2 - 1) ≤ Fintype.card F ^ (n / 2) := by
            rw [show n / 2 = (n / 2 - 1) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_right _ hq3
          omega
      by_cases hall_li : ∀ v ∈ S, ∀ w ∈ S, LinearIndependent F ![v, w] → B v w = 0
      · have hAM := card_le_maxKLOrthogonalCard_two_two_add_finrank hS hall_li
        rw [hn] at hAM; have hn_le := finrank_le_pow_half hq3 n hn2; omega
      · push Not at hall_li; obtain ⟨x, hxS, y, hyS, hxy_li, hBxy⟩ := hall_li
        by_cases hxy_self : B x x = 0 ∨ B y y = 0
        · exact hfirst_case hxS hyS hxy_li hBxy hxy_self
        · push Not at hxy_self; obtain ⟨hxx, hyy⟩ := hxy_self
          have hxy_ne := ne_of_linearIndependent_pair hxy_li
          by_cases hSxy_orth : IsOrthogonalSet B (pairOrthSubset B S x y : Set V)
          · have hSa := hNeigh_le hxS; have hSb := hNeigh_le hyS
            have hSc := (card_le_maxKLOrthogonalCard
              (isKLOrthogonal_two_two_iff.mpr hSxy_orth)).trans hS22_le
            have hdec := card_le_firstDecomp_of_ne_zero hBsymm hxS hyS hxy_ne hBxy; omega
          · rw [isOrthogonalSet_iff, Set.Pairwise] at hSxy_orth
            have hnot_pair : ¬ ∀ v ∈ pairOrthSubset B S x y, ∀ w ∈ pairOrthSubset B S x y,
                v ≠ w → B v w = 0 := fun hp ↦ hSxy_orth ⟨fun z hz ↦
              (isKLOrthogonal_iff.mp hS).1 z (mem_pairOrthSubset_iff.mp hz).1,
              fun _ hv _ hw hvw ↦ hp _ hv _ hw hvw⟩
            push Not at hnot_pair
            obtain ⟨v, hv_xy, w, hw_xy, hvw_ne, hBvw⟩ := hnot_pair
            obtain ⟨hvS, hvx0, hvy0⟩ := mem_pairOrthSubset_iff.mp hv_xy
            obtain ⟨hwS, hwx0, hwy0⟩ := mem_pairOrthSubset_iff.mp hw_xy
            by_cases hvw_self : B v v = 0 ∨ B w w = 0
            · exact hfirst_case hvS hwS
                (linearIndependent_pair_of_apply_ne_zero_of_self_eq_zero hBvw hvw_self)
                hBvw hvw_self
            · push Not at hvw_self; obtain ⟨hvv, hww⟩ := hvw_self
              by_cases hy_Rv : ∃ z ∈ selfOrthNeigh B S v, B y z ≠ 0
              · obtain ⟨z, hzRv, hByz⟩ := hy_Rv
                have hzz := (mem_selfOrthNeigh_iff.mp hzRv).2.2.2
                exact hfirst_case hyS (mem_selfOrthNeigh_iff.mp hzRv).1
                  (linearIndependent_pair_of_apply_ne_zero_of_self_eq_zero hByz (Or.inr hzz))
                  hByz (Or.inr hzz)
              · push Not at hy_Rv
                by_cases hw_Rx : ∃ z ∈ selfOrthNeigh B S x, B w z ≠ 0
                · obtain ⟨z, hzRx, hBwz⟩ := hw_Rx
                  have hzz := (mem_selfOrthNeigh_iff.mp hzRx).2.2.2
                  exact hfirst_case hwS (mem_selfOrthNeigh_iff.mp hzRx).1
                    (linearIndependent_pair_of_apply_ne_zero_of_self_eq_zero hBwz (Or.inr hzz))
                    hBwz (Or.inr hzz)
                · push Not at hw_Rx
                  have hxv0 : B x v = 0 := (hBsymm.eq x v).trans hvx0
                  have hxv_li : LinearIndependent F ![x, v] := by
                    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
                    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
                    fin_cases i
                    · exact (mul_eq_zero.mp (by
                        simpa [BilinForm.add_left, BilinForm.smul_left, hvx0,
                          BilinForm.zero_left] using congr_arg (fun z ↦ B z x) hc)).resolve_right
                        hxx
                    · exact (mul_eq_zero.mp (by
                        simpa [BilinForm.add_left, BilinForm.smul_left, hxv0,
                          BilinForm.zero_left] using congr_arg (fun z ↦ B z v) hc)).resolve_right
                        hvv
                  have hxv_det : B x v ^ 2 ≠ B x x * B v v := by
                    rw [hxv0, zero_pow (by omega)]; exact (mul_ne_zero hxx hvv).symm
                  have hp_xv := hpair_bound hxv_li hxv_det
                  have hdec_xv := card_le_firstDecomp B hxS hvS
                  have horth_Sv :=
                    (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hvS)).2
                  have hw_in_Sv : w ∈ nonOrthNeigh B S v :=
                    mem_nonOrthNeigh_iff.mpr ⟨hwS, hvw_ne.symm, (hBsymm.eq w v).symm ▸ hBvw⟩
                  have hdim_Vv := dim_selfOrthSpan_le_pred_of_orth_pair hBsymm hBnd hS
                    hvS hyS hwS hyy hww hwy0 fun z hz ↦
                    ⟨(hBsymm.eq z y).trans (hy_Rv z hz),
                      horth_Sv (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hz))
                        hw_in_Sv fun hzw ↦ hww (hzw ▸ (mem_selfOrthNeigh_iff.mp hz).2.2.2)⟩
                  have horth_Sx :=
                    (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hxS)).2
                  have hy_in_Sx : y ∈ nonOrthNeigh B S x :=
                    mem_nonOrthNeigh_iff.mpr ⟨hyS, hxy_ne.symm, (hBsymm.eq y x).symm ▸ hBxy⟩
                  have hdim_Vx := dim_selfOrthSpan_le_pred_of_orth_pair hBsymm hBnd hS
                    hxS hyS hwS hyy hww hwy0 fun z hz ↦
                    ⟨horth_Sx (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hz))
                        hy_in_Sx fun hzy ↦ hyy (hzy ▸ (mem_selfOrthNeigh_iff.mp hz).2.2.2),
                      (hBsymm.eq z w).trans (hw_Rx z hz)⟩
                  by_cases hn4 : n < 4
                  · simp only [hn4, ↓reduceIte] at hp_xv
                    have hVx0 : Module.finrank F (selfOrthSpan B S x) = 0 := by
                      have h := hdim_Vx.2; rw [hn] at h; omega
                    have hVv0 : Module.finrank F (selfOrthSpan B S v) = 0 := by
                      have h := hdim_Vv.2; rw [hn] at h; omega
                    have hSx_le := card_nonOrthNeigh_le_pred_of_empty_selfOrth hBsymm hS
                      hxS hvS hwS hvw_ne hBvw hvx0 hwx0 hVx0
                    have hSv_le := card_nonOrthNeigh_le_pred_of_empty_selfOrth hBsymm hS
                      hvS hxS hyS hxy_ne hBxy hxv0 ((hBsymm.eq y v).trans hvy0) hVv0
                    rw [hn] at hSx_le hSv_le; rw [show n / 2 = 1 by omega, pow_one]; omega
                  · simp only [hn4, ↓reduceIte] at hp_xv
                    have hSx_le := card_nonOrthNeigh_le_of_dim_selfOrthSpan_le hq3 (by omega)
                      hBsymm hBnd hS hxS hdim_Vx.2
                    have hSv_le := card_nonOrthNeigh_le_of_dim_selfOrthSpan_le hq3 (by omega)
                      hBsymm hBnd hS hvS hdim_Vv.2
                    rw [hn] at hSx_le hSv_le
                    have hq_ge3 : 3 ≤ Fintype.card F ^ (n / 2 - 1) :=
                      (show 3 ≤ Fintype.card F ^ 1 by rw [pow_one]; exact hq3).trans
                        (Nat.pow_le_pow_right (by omega) (by omega))
                    have hmul : 3 * (3 * Fintype.card F ^ (n / 2 - 1)) ≤
                        3 * Fintype.card F ^ (n / 2) := by
                      rw [show n / 2 = (n / 2 - 1) + 1 by omega, pow_succ']
                      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hq3)
                    omega

/-- Every $(3, 2)$-orthogonal subset $S$ with respect to a non-degenerate symmetric bilinear form
$B$ on a finite-dimensional vector space $V$ over a finite field $F$ of odd cardinality satisfies
$|S| \le 3 |F|^{\lfloor \dim_F(V) / 2 \rfloor}$. -/
theorem card_le_three_mul_pow_half_finrank {F : Type u} {V : Type v} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 3 * Fintype.card F ^ (Module.finrank F V / 2) :=
  card_le_three_mul_pow_aux hq (Module.finrank F V) rfl hBsymm hBnd hS

/-- Coordinate specialization of `card_le_three_mul_pow_half_finrank` to $\mathbb{F}_q^n$ for odd
$q$. -/
theorem card_le_three_mul_pow_half_pi {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F))) :
    S.card ≤ 3 * Fintype.card F ^ (n / 2) := by
  simpa [Module.finrank_fin_fun] using card_le_three_mul_pow_half_finrank hq hBsymm hBnd hS

end FirstDecompositionAndAMBound

end Papers.arxiv_2101_09597
