module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.Nilmanifold
public import Papers.arxiv_2107_04760.FolnerNets
public import Papers.arxiv_2107_04760.UniformLattices

import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Monotile Følner Sequences, Heisenberg Box Tiles, and Box Decompositions

This module formalizes Appendix B of *Leptin densities in amenable groups* by Felix Pogorzelski,
Christoph Richard, and Nicolae Strungaru (`arXiv:2107.04760`), proved under standard Lean axioms.

Given a locally compact group $G$, we study:
1. **Right and left monotiles and topologically nested monotile Følner sequences**: predicates
   `IsRightMonotile`, `IsLeftMonotile`, `IsMonotileFolnerSeq`, and
   `IsTopologicallyNestedMonotileSeq`, together with inversion duality and bridges from strict
   fundamental domains whose closure has interior contained in the fundamental domain.
2. **Explicit topologically nested monotile strong Følner sequence on the real Heisenberg group**:
   on `TauCeti.HeisenbergGroup ℝ` with canonical Haar measure
   `TauCeti.HeisenbergGroup.haarMeasure`, we construct the parabolically scaled uniform lattices
   `heisenbergScaledLattice n`, strict left/right fundamental domains `heisenbergBoxDomain n`, and
   compact box monotiles `heisenbergBoxTile n`, proving the $\varepsilon$-shift topological
   nesting inclusion, strong Følner convergence, and amenability of `TauCeti.HeisenbergGroup ℝ`.
3. **Box-decomposition lower Leptin bound**: interior-limit equality for `lowerNetBeurlingDensity`
   along strong Følner nets, the repaired finite monotile box-decomposition lemma, and a direct
   box-decomposition proof of `lowerNetBeurlingDensity m ν A ≤ lowerLeptinDensity m ν` without
   outer-regularity hypotheses on $\nu$.
4. **Counterexample to the literal disjoint-interior cover inclusion**: a genuine-carrier
   counterexample on `Multiplicative ℝ` showing that a positive-measure compact interval of length
   $n + 2$ cannot be covered by pairwise disjoint translates of open intervals of length $n + 1$.

## Main declarations

- **Monotiles and nested monotile sequences**: `IsRightMonotile`, `IsLeftMonotile`,
  `isLeftMonotile_inv_iff`, `isRightMonotile_inv_iff`, `isRightMonotile_closure`,
  `isLeftMonotile_closure`, `IsRightFundamentalDomain.isRightMonotile_closure`,
  `IsLeftFundamentalDomain.isLeftMonotile_closure`, `IsMonotileFolnerSeq`,
  `IsTopologicallyNestedMonotileSeq`, `isTopologicallyNestedMonotileSeq_iff_mul_subset_interior`.
- **Heisenberg group monotile strong Følner sequence**: `heisenbergScaledLattice`,
  `heisenbergBoxDomain`, `heisenbergBoxTile`, `heisenbergBoxTile_eq_Icc`,
  `interior_heisenbergBoxTile`, `haarMeasure_heisenbergBoxDomain`,
  `haarMeasure_heisenbergBoxTile`, `isUniformLattice_heisenbergScaledLattice`,
  `isRightFundamentalDomain_heisenbergBoxDomain`, `isLeftFundamentalDomain_heisenbergBoxDomain`,
  `isRightMonotile_heisenbergBoxTile`, `isLeftMonotile_heisenbergBoxTile`,
  `heisenbergBoxTile_mul_eps_subset_interior`, `isStrongFolnerNet_heisenbergBoxTile`,
  `isMonotileFolnerSeq_heisenbergBoxTile`, `isTopologicallyNestedMonotileSeq_heisenbergBoxTile`,
  `amenable_heisenbergGroup`.
- **Interior limit, finite box decomposition, and lower Leptin bound**:
  `sdiff_interior_mul_singleton_subset_strongFolnerBoundary`,
  `netLiminf_iInf_interior_div_eq_lowerNetBeurlingDensity`, `isNetLimit_iInf_interior_div_iff`,
  `IsStrongFolnerNet.eventually_interior_nonempty`,
  `IsRightMonotile.exists_finset_box_decomposition`,
  `lowerNetBeurlingDensity_le_lowerLeptinDensity_of_monotile`,
  `IsTopologicallyNestedMonotileSeq.lowerNetBeurlingDensity_le_lowerLeptinDensity`,
  `not_exists_pairwiseDisjoint_interior_cover_real`.

## Source correspondence

- `main.tex`, Appendix B (lines 1380–1459):
  - Lines 1386–1390 (`\label{defi:monotiles}`, Definition B.1): `IsRightMonotile`,
    `IsLeftMonotile`, `IsMonotileFolnerSeq`, `IsTopologicallyNestedMonotileSeq`.
  - Lines 1396–1408 (Example B.2 on $H_3(\mathbb{R})$): `heisenbergScaledLattice`,
    `heisenbergBoxDomain`, `heisenbergBoxTile`, `isRightFundamentalDomain_heisenbergBoxDomain`,
    `isLeftFundamentalDomain_heisenbergBoxDomain`, `heisenbergBoxTile_mul_eps_subset_interior`,
    `isStrongFolnerNet_heisenbergBoxTile`, `isTopologicallyNestedMonotileSeq_heisenbergBoxTile`,
    `amenable_heisenbergGroup`.
  - Lines 1412–1459 (box-decomposition proof of $B^-_{\mathcal{A}} \le L^-_\nu$):
    `netLiminf_iInf_interior_div_eq_lowerNetBeurlingDensity`,
    `IsRightMonotile.exists_finset_box_decomposition`,
    `lowerNetBeurlingDensity_le_lowerLeptinDensity_of_monotile`,
    `IsTopologicallyNestedMonotileSeq.lowerNetBeurlingDensity_le_lowerLeptinDensity`.

## Formalization Notes

- In `main.tex` (`arXiv:2107.04760`, Appendix B, line 1439), the
  displayed chain in the box-decomposition proof writes
  $A \subseteq \dot{\bigcup}_{i \in I} B_n s_i \subseteq \bigcup_{i \in I} A_n s_i \subseteq K A$,
  where $B_n = \mathring{A}_n$. Because the translates $B_n s_i$ are open and pairwise disjoint, a
  connected positive-measure compact set $A$ of measure exceeding $m(B_n)$ cannot be covered by
  $\dot{\bigcup}_{i \in I} B_n s_i$; `not_exists_pairwiseDisjoint_interior_cover_real` exhibits a
  concrete counterexample on `Multiplicative ℝ` with $A_n = [0, n + 1]$ and $A = [0, n + 2]$ for
  every $n \in \mathbb{N}$. The downstream inequality chain at lines 1446–1449 uses only
  $A \subseteq \bigcup_{i \in I} A_n s_i$ and
  $\dot{\bigcup}_{i \in I} B_n s_i \subseteq \bigcup_{i \in I} A_n s_i \subseteq K A$, which hold
  unconditionally and are formalized in `IsRightMonotile.exists_finset_box_decomposition`.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Monotiles and topologically nested monotile Følner sequences -/

section MonotileDefs

/-- A compact subset `A ⊆ G` is a **right monotile** for `G` if there exists a countable subset
`T ⊆ G` such that `A * T = Set.univ` and distinct right `T`-translates of `interior A` are
pairwise disjoint. -/
def IsRightMonotile {G : Type*} [Mul G] [TopologicalSpace G] (A : Set G) : Prop :=
  IsCompact A ∧ ∃ T : Set G, T.Countable ∧ A * T = Set.univ ∧
    T.Pairwise fun s t ↦ Disjoint (interior A * {s}) (interior A * {t})

/-- Propositional unfolding of `IsRightMonotile`. -/
theorem isRightMonotile_def {G : Type*} [Mul G] [TopologicalSpace G] (A : Set G) :
    IsRightMonotile A ↔ IsCompact A ∧ ∃ T : Set G, T.Countable ∧ A * T = Set.univ ∧
      T.Pairwise fun s t ↦ Disjoint (interior A * {s}) (interior A * {t}) := Iff.rfl

@[simp, grind =]
theorem isRightMonotile_iff {G : Type*} [Mul G] [TopologicalSpace G] {A : Set G} :
    IsRightMonotile A ↔ IsCompact A ∧ ∃ T : Set G, T.Countable ∧ A * T = Set.univ ∧
      T.Pairwise fun s t ↦ Disjoint (interior A * {s}) (interior A * {t}) := Iff.rfl

/-- A compact subset `A ⊆ G` is a **left monotile** for `G` if there exists a countable subset
`T ⊆ G` such that `T * A = Set.univ` and distinct left `T`-translates of `interior A` are
pairwise disjoint. -/
def IsLeftMonotile {G : Type*} [Mul G] [TopologicalSpace G] (A : Set G) : Prop :=
  IsCompact A ∧ ∃ T : Set G, T.Countable ∧ T * A = Set.univ ∧
    T.Pairwise fun s t ↦ Disjoint ({s} * interior A) ({t} * interior A)

/-- Propositional unfolding of `IsLeftMonotile`. -/
theorem isLeftMonotile_def {G : Type*} [Mul G] [TopologicalSpace G] (A : Set G) :
    IsLeftMonotile A ↔ IsCompact A ∧ ∃ T : Set G, T.Countable ∧ T * A = Set.univ ∧
      T.Pairwise fun s t ↦ Disjoint ({s} * interior A) ({t} * interior A) := Iff.rfl

@[simp, grind =]
theorem isLeftMonotile_iff {G : Type*} [Mul G] [TopologicalSpace G] {A : Set G} :
    IsLeftMonotile A ↔ IsCompact A ∧ ∃ T : Set G, T.Countable ∧ T * A = Set.univ ∧
      T.Pairwise fun s t ↦ Disjoint ({s} * interior A) ({t} * interior A) := Iff.rfl

/-- Every right monotile is compact. -/
theorem IsRightMonotile.isCompact {G : Type*} [Mul G] [TopologicalSpace G] {A : Set G}
    (hA : IsRightMonotile A) : IsCompact A := hA.1

/-- Every left monotile is compact. -/
theorem IsLeftMonotile.isCompact {G : Type*} [Mul G] [TopologicalSpace G] {A : Set G}
    (hA : IsLeftMonotile A) : IsCompact A := hA.1

private lemma interior_inv_eq {G : Type*} [InvolutiveInv G] [TopologicalSpace G] [ContinuousInv G]
    (A : Set G) : interior A⁻¹ = (interior A)⁻¹ := by
  simpa [Homeomorph.coe_inv, Set.image_inv_eq_inv] using
    ((Homeomorph.inv G).image_interior A).symm

/-- Pointwise inversion exchanges left and right monotiles on a topological group. -/
theorem isLeftMonotile_inv_iff {G : Type*} [DivisionMonoid G] [TopologicalSpace G]
    [ContinuousInv G] {A : Set G} :
    IsLeftMonotile A⁻¹ ↔ IsRightMonotile A := by
  rw [isLeftMonotile_iff, isRightMonotile_iff]
  refine ⟨fun ⟨hc, T, hTc, hcov, hdisj⟩ ↦ ?_, fun ⟨hc, T, hTc, hcov, hdisj⟩ ↦ ?_⟩
  · refine ⟨by simpa using hc.inv, T⁻¹, by simpa [Set.image_inv_eq_inv] using hTc.image Inv.inv,
      ?_, fun s hs t ht hne ↦ ?_⟩
    · rw [← inv_inv A, ← mul_inv_rev, hcov, inv_univ]
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hne' : s⁻¹ ≠ t⁻¹ := fun h ↦ hne (inv_injective h)
      have h1 : x⁻¹ ∈ ({s⁻¹} * interior A⁻¹) := by
        rw [interior_inv_eq, ← inv_singleton, ← mul_inv_rev]; exact Set.inv_mem_inv.mpr hx₁
      have h2 : x⁻¹ ∈ ({t⁻¹} * interior A⁻¹) := by
        rw [interior_inv_eq, ← inv_singleton, ← mul_inv_rev]; exact Set.inv_mem_inv.mpr hx₂
      exact Set.disjoint_left.mp (hdisj (Set.mem_inv.mp hs) (Set.mem_inv.mp ht) hne') h1 h2
  · refine ⟨hc.inv, T⁻¹, by simpa [Set.image_inv_eq_inv] using hTc.image Inv.inv,
      ?_, fun s hs t ht hne ↦ ?_⟩
    · rw [← mul_inv_rev, hcov, inv_univ]
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hne' : s⁻¹ ≠ t⁻¹ := fun h ↦ hne (inv_injective h)
      have h1 : x⁻¹ ∈ interior A * {s⁻¹} := by
        have hx₁' : x ∈ ({s} * (interior A)⁻¹) := by rwa [interior_inv_eq] at hx₁
        rw [← inv_inv s, ← inv_singleton, ← mul_inv_rev] at hx₁'
        exact Set.mem_inv.mp hx₁'
      have h2 : x⁻¹ ∈ interior A * {t⁻¹} := by
        have hx₂' : x ∈ ({t} * (interior A)⁻¹) := by rwa [interior_inv_eq] at hx₂
        rw [← inv_inv t, ← inv_singleton, ← mul_inv_rev] at hx₂'
        exact Set.mem_inv.mp hx₂'
      exact Set.disjoint_left.mp (hdisj (Set.mem_inv.mp hs) (Set.mem_inv.mp ht) hne') h1 h2

/-- Pointwise inversion exchanges right and left monotiles on a topological group. -/
theorem isRightMonotile_inv_iff {G : Type*} [DivisionMonoid G] [TopologicalSpace G]
    [ContinuousInv G] {A : Set G} :
    IsRightMonotile A⁻¹ ↔ IsLeftMonotile A := by
  rw [← isLeftMonotile_inv_iff, inv_inv]

/-- If `F ⊆ G` has compact closure, covers `G` under right multiplication by a countable set `T`,
satisfies `interior (closure F) ⊆ F`, and has pairwise disjoint right `T`-translates, then
`closure F` is a right monotile. -/
theorem isRightMonotile_closure {G : Type*} [Mul G] [TopologicalSpace G] {F T : Set G}
    (hFc : IsCompact (closure F)) (hTc : T.Countable) (hcov : F * T = Set.univ)
    (hint : interior (closure F) ⊆ F)
    (hdisj : T.Pairwise fun s t ↦ Disjoint (F * {s}) (F * {t})) :
    IsRightMonotile (closure F) := by
  refine ⟨hFc, T, hTc, univ_subset_iff.mp (hcov ▸ mul_subset_mul_right subset_closure),
    fun s hs t ht hne ↦ ?_⟩
  exact (hdisj hs ht hne).mono (mul_subset_mul_right hint) (mul_subset_mul_right hint)

/-- If `F ⊆ G` has compact closure, covers `G` under left multiplication by a countable set `T`,
satisfies `interior (closure F) ⊆ F`, and has pairwise disjoint left `T`-translates, then
`closure F` is a left monotile. -/
theorem isLeftMonotile_closure {G : Type*} [Mul G] [TopologicalSpace G] {F T : Set G}
    (hFc : IsCompact (closure F)) (hTc : T.Countable) (hcov : T * F = Set.univ)
    (hint : interior (closure F) ⊆ F)
    (hdisj : T.Pairwise fun s t ↦ Disjoint ({s} * F) ({t} * F)) :
    IsLeftMonotile (closure F) := by
  refine ⟨hFc, T, hTc, univ_subset_iff.mp (hcov ▸ mul_subset_mul_left subset_closure),
    fun s hs t ht hne ↦ ?_⟩
  exact (hdisj hs ht hne).mono (mul_subset_mul_left hint) (mul_subset_mul_left hint)

/-- The closure of a strict right fundamental domain `F` for a countable subgroup `Γ ≤ G` is a
right monotile whenever `interior (closure F) ⊆ F`. -/
theorem IsRightFundamentalDomain.isRightMonotile_closure {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {Γ : Subgroup G} [Countable Γ] {F : Set G}
    (hF : IsRightFundamentalDomain Γ F) (hint : interior (closure F) ⊆ F) :
    IsRightMonotile (closure F) :=
  Papers.arxiv_2107_04760.isRightMonotile_closure hF.isCompact_closure (Set.to_countable _)
    hF.mul_coe_eq_univ hint fun s hs t ht hne ↦
      hF.pairwise_disjoint_mul fun h : (⟨s, hs⟩ : Γ) = ⟨t, ht⟩ ↦ hne (congrArg Subtype.val h)

/-- The closure of a strict left fundamental domain `F` for a countable subgroup `Γ ≤ G` is a
left monotile whenever `interior (closure F) ⊆ F`. -/
theorem IsLeftFundamentalDomain.isLeftMonotile_closure {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {Γ : Subgroup G} [Countable Γ] {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) (hint : interior (closure F) ⊆ F) :
    IsLeftMonotile (closure F) := by
  refine Papers.arxiv_2107_04760.isLeftMonotile_closure hF.isCompact_closure
    (Set.to_countable _) hF.coe_mul_eq_univ hint fun s hs t ht hne ↦ ?_
  simpa only [singleton_mul, ← image_smul, smul_eq_mul] using
    hF.pairwise_disjoint_smul fun h : (⟨s, hs⟩ : Γ) = ⟨t, ht⟩ ↦ hne (congrArg Subtype.val h)

/-- A sequence `A : ℕ → Set G` is a **monotile Følner sequence** with respect to `m` if `A` is a
Følner net and each `A n` is a right monotile for `G`. -/
def IsMonotileFolnerSeq {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) (A : ℕ → Set G) : Prop :=
  IsFolnerNet m A ∧ ∀ n : ℕ, IsRightMonotile (A n)

/-- Propositional unfolding of `IsMonotileFolnerSeq`. -/
theorem isMonotileFolnerSeq_def {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) (A : ℕ → Set G) :
    IsMonotileFolnerSeq m A ↔ IsFolnerNet m A ∧ ∀ n : ℕ, IsRightMonotile (A n) := Iff.rfl

@[simp, grind =]
theorem isMonotileFolnerSeq_iff {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    {m : Measure G} {A : ℕ → Set G} :
    IsMonotileFolnerSeq m A ↔ IsFolnerNet m A ∧ ∀ n : ℕ, IsRightMonotile (A n) := Iff.rfl

/-- Every monotile Følner sequence is a Følner net. -/
theorem IsMonotileFolnerSeq.isFolnerNet {G : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] {m : Measure G} {A : ℕ → Set G} (hA : IsMonotileFolnerSeq m A) :
    IsFolnerNet m A := hA.1

/-- Each term of a monotile Følner sequence is a right monotile. -/
theorem IsMonotileFolnerSeq.isRightMonotile {G : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] {m : Measure G} {A : ℕ → Set G} (hA : IsMonotileFolnerSeq m A) (n : ℕ) :
    IsRightMonotile (A n) := hA.2 n

/-- A sequence `A : ℕ → Set G` is a **topologically nested monotile Følner sequence** if it is a
monotile Følner sequence and for every `n : ℕ` there exists `s : G` with
`A n ⊆ interior (A (n + 1)) * {s}`. -/
def IsTopologicallyNestedMonotileSeq {G : Type*} [Mul G] [TopologicalSpace G] [MeasurableSpace G]
    (m : Measure G) (A : ℕ → Set G) : Prop :=
  IsMonotileFolnerSeq m A ∧ ∀ n : ℕ, ∃ s : G, A n ⊆ interior (A (n + 1)) * {s}

/-- Propositional unfolding of `IsTopologicallyNestedMonotileSeq`. -/
theorem isTopologicallyNestedMonotileSeq_def {G : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] (m : Measure G) (A : ℕ → Set G) :
    IsTopologicallyNestedMonotileSeq m A ↔
      IsMonotileFolnerSeq m A ∧ ∀ n : ℕ, ∃ s : G, A n ⊆ interior (A (n + 1)) * {s} := Iff.rfl

@[simp, grind =]
theorem isTopologicallyNestedMonotileSeq_iff {G : Type*} [Mul G] [TopologicalSpace G]
    [MeasurableSpace G] {m : Measure G} {A : ℕ → Set G} :
    IsTopologicallyNestedMonotileSeq m A ↔
      IsMonotileFolnerSeq m A ∧ ∀ n : ℕ, ∃ s : G, A n ⊆ interior (A (n + 1)) * {s} := Iff.rfl

/-- Every topologically nested monotile Følner sequence is a monotile Følner sequence. -/
theorem IsTopologicallyNestedMonotileSeq.isMonotileFolnerSeq {G : Type*} [Mul G]
    [TopologicalSpace G] [MeasurableSpace G] {m : Measure G} {A : ℕ → Set G}
    (hA : IsTopologicallyNestedMonotileSeq m A) : IsMonotileFolnerSeq m A := hA.1

/-- Equivalence on groups between `∃ s, A n ⊆ interior (A (n + 1)) * {s}` and
`∃ t, A n * {t} ⊆ interior (A (n + 1))` via `t = s⁻¹`. -/
theorem isTopologicallyNestedMonotileSeq_iff_mul_subset_interior {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] {m : Measure G} {A : ℕ → Set G} :
    IsTopologicallyNestedMonotileSeq m A ↔
      IsMonotileFolnerSeq m A ∧ ∀ n : ℕ, ∃ t : G, A n * {t} ⊆ interior (A (n + 1)) := by
  rw [isTopologicallyNestedMonotileSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨s⁻¹, ?_⟩,
    fun ⟨t, ht⟩ ↦ ⟨t⁻¹, ?_⟩⟩
  · rintro _ ⟨a, ha, y, rfl, rfl⟩
    rcases hs ha with ⟨b, hb, z, rfl, rfl⟩
    simpa [mul_assoc] using hb
  · intro a ha
    exact ⟨a * t, ht ⟨a, ha, t, rfl, rfl⟩, t⁻¹, rfl, by group⟩

end MonotileDefs

/-! ### 2. Topologically nested monotile strong Følner sequence on the Heisenberg group -/

section HeisenbergExample

open TauCeti.HeisenbergGroup

/-- The parabolically scaled integer lattice
$\Gamma_n = \{(k, l, m) \in H_3(\mathbb{R}) \mid k, l \in n\mathbb{Z},\; m \in n^2\mathbb{Z}\}$ in
`TauCeti.HeisenbergGroup ℝ`. -/
def heisenbergScaledLattice (n : ℕ) : Subgroup (HeisenbergGroup ℝ) where
  carrier := {g | ∃ a b c : ℤ, g = ⟨(n : ℝ) * a, (n : ℝ) * b, (n : ℝ) ^ 2 * c⟩}
  one_mem' := ⟨0, 0, 0, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂ + a₁ * b₂, by ext <;> push_cast <;> simp <;> ring⟩
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨-a, -b, -c + a * b, by ext <;> push_cast <;> simp; ring⟩

/-- Definitional carrier equation for `heisenbergScaledLattice`. -/
theorem heisenbergScaledLattice_def (n : ℕ) :
    (heisenbergScaledLattice n : Set (HeisenbergGroup ℝ)) =
      {g | ∃ a b c : ℤ, g = ⟨(n : ℝ) * a, (n : ℝ) * b, (n : ℝ) ^ 2 * c⟩} := by rfl

@[simp, grind =]
theorem mem_heisenbergScaledLattice_iff {n : ℕ} {g : HeisenbergGroup ℝ} :
    g ∈ heisenbergScaledLattice n ↔
      ∃ a b c : ℤ, g = ⟨(n : ℝ) * a, (n : ℝ) * b, (n : ℝ) ^ 2 * c⟩ := Iff.rfl

/-- Divisibility characterization of `heisenbergScaledLattice n` as
$\{(k, l, m) \in \mathbb{Z}^3 \mid n \mid k,\; n \mid l,\; n^2 \mid m\}$. -/
theorem mem_heisenbergScaledLattice_iff_dvd {n : ℕ} {g : HeisenbergGroup ℝ} :
    g ∈ heisenbergScaledLattice n ↔
      ∃ k l m : ℤ, (n : ℤ) ∣ k ∧ (n : ℤ) ∣ l ∧ ((n : ℤ) ^ 2) ∣ m ∧ g = ⟨k, l, m⟩ := by
  rw [mem_heisenbergScaledLattice_iff]
  refine ⟨fun ⟨a, b, c, h⟩ ↦ ⟨(n : ℤ) * a, (n : ℤ) * b, (n : ℤ) ^ 2 * c, dvd_mul_right _ _,
    dvd_mul_right _ _, dvd_mul_right _ _, by simpa using h⟩, ?_⟩
  rintro ⟨k, l, m, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, rfl⟩
  exact ⟨a, b, c, by push_cast; rfl⟩

/-- Every scaled Heisenberg lattice `heisenbergScaledLattice n` is countable. -/
theorem countable_heisenbergScaledLattice (n : ℕ) : Countable (heisenbergScaledLattice n) := by
  change Countable (heisenbergScaledLattice n : Set (HeisenbergGroup ℝ))
  rw [Set.countable_coe_iff, heisenbergScaledLattice_def]
  have hsub : {g : HeisenbergGroup ℝ |
      ∃ a b c : ℤ, g = ⟨(n : ℝ) * a, (n : ℝ) * b, (n : ℝ) ^ 2 * c⟩} =
      Set.range (fun p : ℤ × ℤ × ℤ ↦
        (⟨(n : ℝ) * p.1, (n : ℝ) * p.2.1, (n : ℝ) ^ 2 * p.2.2⟩ : HeisenbergGroup ℝ)) := by
    ext g; simp [eq_comm]
  rw [hsub]
  exact Set.countable_range _

/-- Scoped countability instance for `heisenbergScaledLattice n`. -/
scoped instance instCountableHeisenbergScaledLattice (n : ℕ) :
    Countable (heisenbergScaledLattice n) :=
  countable_heisenbergScaledLattice n

/-- The half-open parabolic box domain
$F_n = [0, n)^2 \times [0, n^2) \subseteq H_3(\mathbb{R})$. -/
def heisenbergBoxDomain (n : ℕ) : Set (HeisenbergGroup ℝ) :=
  {g | g.x ∈ Ico (0 : ℝ) n ∧ g.y ∈ Ico (0 : ℝ) n ∧ g.z ∈ Ico (0 : ℝ) ((n : ℝ) ^ 2)}

/-- Definitional equation for `heisenbergBoxDomain`. -/
theorem heisenbergBoxDomain_def (n : ℕ) :
    heisenbergBoxDomain n =
      {g | g.x ∈ Ico (0 : ℝ) n ∧ g.y ∈ Ico (0 : ℝ) n ∧ g.z ∈ Ico (0 : ℝ) ((n : ℝ) ^ 2)} := by rfl

@[simp, grind =]
theorem mem_heisenbergBoxDomain_iff {n : ℕ} {g : HeisenbergGroup ℝ} :
    g ∈ heisenbergBoxDomain n ↔
      g.x ∈ Ico (0 : ℝ) n ∧ g.y ∈ Ico (0 : ℝ) n ∧ g.z ∈ Ico (0 : ℝ) ((n : ℝ) ^ 2) := Iff.rfl

/-- The closed parabolic box tile $A_n = \overline{F}_n \subseteq H_3(\mathbb{R})$. -/
def heisenbergBoxTile (n : ℕ) : Set (HeisenbergGroup ℝ) :=
  closure (heisenbergBoxDomain n)

/-- Definitional equation for `heisenbergBoxTile`. -/
theorem heisenbergBoxTile_def (n : ℕ) :
    heisenbergBoxTile n = closure (heisenbergBoxDomain n) := by rfl

private noncomputable def heisenbergDilation {c : ℝ} (hc : c ≠ 0) :
    HeisenbergGroup ℝ ≃ₜ* HeisenbergGroup ℝ where
  toFun g := ⟨c * g.x, c * g.y, c ^ 2 * g.z⟩
  invFun g := ⟨c⁻¹ * g.x, c⁻¹ * g.y, (c ^ 2)⁻¹ * g.z⟩
  left_inv g := by
    ext <;> simp [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]
  right_inv g := by
    ext <;> simp [mul_inv_cancel_left₀ hc, mul_inv_cancel_left₀ (pow_ne_zero 2 hc)]
  map_mul' a b := by ext <;> simp <;> ring
  continuous_toFun := continuous_iff.mpr ⟨by fun_prop, by fun_prop, by fun_prop⟩
  continuous_invFun := continuous_iff.mpr ⟨by fun_prop, by fun_prop, by fun_prop⟩

private lemma heisenbergScaledLattice_eq_map {n : ℕ} (hn : 0 < n) :
    heisenbergScaledLattice n =
      intSubgroup.map
        (heisenbergDilation (c := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne')).toMonoidHom := by
  ext g
  simp only [mem_heisenbergScaledLattice_iff, Subgroup.mem_map, mem_intSubgroup_iff]
  refine ⟨fun ⟨a, b, c, h⟩ ↦ ⟨⟨a, b, c⟩, ⟨a, b, c, rfl⟩, h.symm⟩, ?_⟩
  rintro ⟨_, ⟨a, b, c, rfl⟩, rfl⟩
  exact ⟨a, b, c, rfl⟩

private lemma heisenbergBoxDomain_eq_image {n : ℕ} (hn : 0 < n) :
    heisenbergBoxDomain n =
      (heisenbergDilation (c := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne')) '' malcevCube := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn'
  set e := heisenbergDilation (c := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne')
  ext g
  rw [show (⇑e : HeisenbergGroup ℝ → HeisenbergGroup ℝ) = ⇑e.toHomeomorph from rfl,
    e.toHomeomorph.image_eq_preimage_symm, mem_preimage]
  change (g.x ∈ Ico (0 : ℝ) n ∧ g.y ∈ Ico (0 : ℝ) n ∧ g.z ∈ Ico (0 : ℝ) ((n : ℝ) ^ 2)) ↔
    (n : ℝ)⁻¹ * g.x ∈ Ico 0 1 ∧ (n : ℝ)⁻¹ * g.y ∈ Ico 0 1 ∧ ((n : ℝ) ^ 2)⁻¹ * g.z ∈ Ico 0 1
  simp only [mem_Ico, mul_nonneg_iff_of_pos_left (inv_pos.mpr hn'),
    mul_nonneg_iff_of_pos_left (inv_pos.mpr hn2),
    inv_mul_lt_iff₀ hn', inv_mul_lt_iff₀ hn2, mul_one]

private lemma haarMeasure_box {S₁ S₂ S₃ : Set ℝ} (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂)
    (h₃ : MeasurableSet S₃) :
    haarMeasure {g : HeisenbergGroup ℝ | g.x ∈ S₁ ∧ g.y ∈ S₂ ∧ g.z ∈ S₃} =
      volume S₁ * (volume S₂ * volume S₃) := by
  have hmeas : MeasurableSet {g : HeisenbergGroup ℝ | g.x ∈ S₁ ∧ g.y ∈ S₂ ∧ g.z ∈ S₃} := by
    rw [show {g : HeisenbergGroup ℝ | g.x ∈ S₁ ∧ g.y ∈ S₂ ∧ g.z ∈ S₃} =
        homeomorphProd ⁻¹' (S₁ ×ˢ S₂ ×ˢ S₃) by ext; simp]
    exact (h₁.prod (h₂.prod h₃)).preimage homeomorphProd.continuous.measurable
  rw [haarMeasure_def, Measure.map_apply homeomorphProd.symm.continuous.measurable hmeas,
    show homeomorphProd.symm ⁻¹' {g : HeisenbergGroup ℝ | g.x ∈ S₁ ∧ g.y ∈ S₂ ∧ g.z ∈ S₃} =
      S₁ ×ˢ S₂ ×ˢ S₃ by ext; simp,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]

/-- For positive `n`, `heisenbergBoxTile n` equals the compact box $[0, n]^2 \times [0, n^2]$. -/
theorem heisenbergBoxTile_eq_Icc {n : ℕ} (hn : 0 < n) :
    heisenbergBoxTile n =
      {g | g.x ∈ Icc (0 : ℝ) n ∧ g.y ∈ Icc (0 : ℝ) n ∧ g.z ∈ Icc (0 : ℝ) ((n : ℝ) ^ 2)} := by
  have hn' : (0 : ℝ) ≠ n := (Nat.cast_pos.mpr hn).ne
  have hn2 : (0 : ℝ) ≠ (n : ℝ) ^ 2 := (sq_pos_of_pos (Nat.cast_pos.mpr hn)).ne
  rw [heisenbergBoxTile_def, show heisenbergBoxDomain n =
      homeomorphProd ⁻¹' (Ico (0 : ℝ) n ×ˢ Ico (0 : ℝ) n ×ˢ Ico (0 : ℝ) ((n : ℝ) ^ 2)) by
    ext; simp [heisenbergBoxDomain_def],
    ← homeomorphProd.preimage_closure, closure_prod_eq, closure_prod_eq,
    closure_Ico hn', closure_Ico hn2]
  ext g; simp; tauto

/-- Coordinate membership characterization of `heisenbergBoxTile n` for `0 < n`. -/
theorem mem_heisenbergBoxTile_iff {n : ℕ} (hn : 0 < n) {g : HeisenbergGroup ℝ} :
    g ∈ heisenbergBoxTile n ↔
      g.x ∈ Icc (0 : ℝ) n ∧ g.y ∈ Icc (0 : ℝ) n ∧ g.z ∈ Icc (0 : ℝ) ((n : ℝ) ^ 2) := by
  rw [heisenbergBoxTile_eq_Icc hn]; rfl

/-- For every `n : ℕ`, the interior of `heisenbergBoxTile n` is the open box
$(0, n)^2 \times (0, n^2)$. -/
theorem interior_heisenbergBoxTile (n : ℕ) :
    interior (heisenbergBoxTile n) =
      {g | g.x ∈ Ioo (0 : ℝ) n ∧ g.y ∈ Ioo (0 : ℝ) n ∧ g.z ∈ Ioo (0 : ℝ) ((n : ℝ) ^ 2)} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : heisenbergBoxDomain 0 = ∅ := by ext g; simp [heisenbergBoxDomain_def]
    simp [heisenbergBoxTile_def, hemp]
  · rw [heisenbergBoxTile_eq_Icc (Nat.pos_of_ne_zero hn),
      show {g : HeisenbergGroup ℝ |
        g.x ∈ Icc (0 : ℝ) n ∧ g.y ∈ Icc (0 : ℝ) n ∧ g.z ∈ Icc (0 : ℝ) ((n : ℝ) ^ 2)} =
        homeomorphProd ⁻¹' (Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) ((n : ℝ) ^ 2)) by
        ext; simp; tauto,
      ← homeomorphProd.preimage_interior, interior_prod_eq, interior_prod_eq,
      interior_Icc, interior_Icc]
    ext g; simp

/-- The half-open box `heisenbergBoxDomain n` has Haar measure $n^4$. -/
theorem haarMeasure_heisenbergBoxDomain (n : ℕ) :
    haarMeasure (heisenbergBoxDomain n) = ENNReal.ofReal ((n : ℝ) ^ 4) := by
  rw [heisenbergBoxDomain_def,
    haarMeasure_box measurableSet_Ico measurableSet_Ico measurableSet_Ico,
    Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 1; ring

/-- The closed box `heisenbergBoxTile n` has Haar measure $n^4$. -/
theorem haarMeasure_heisenbergBoxTile (n : ℕ) :
    haarMeasure (heisenbergBoxTile n) = ENNReal.ofReal ((n : ℝ) ^ 4) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : heisenbergBoxDomain 0 = ∅ := by ext g; simp [heisenbergBoxDomain_def]
    simp [heisenbergBoxTile_def, hemp]
  · rw [heisenbergBoxTile_eq_Icc (Nat.pos_of_ne_zero hn),
      haarMeasure_box measurableSet_Icc measurableSet_Icc measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1; ring

/-- For every `n > 0`, `heisenbergScaledLattice n` is a uniform lattice in
`TauCeti.HeisenbergGroup ℝ`. -/
theorem isUniformLattice_heisenbergScaledLattice {n : ℕ} (hn : 0 < n) :
    (heisenbergScaledLattice n).IsUniformLattice := by
  have hint : intSubgroup.IsUniformLattice :=
    (Subgroup.isUniformLattice_iff intSubgroup).mpr ⟨inferInstance, inferInstance⟩
  rw [heisenbergScaledLattice_eq_map hn]
  exact (Subgroup.isUniformLattice_map_continuousMulEquiv_iff _ intSubgroup).mpr hint

private lemma existsUnique_left_mul_mem_malcevCube (g : HeisenbergGroup ℝ) :
    ∃! γ : intSubgroup, (γ : HeisenbergGroup ℝ) * g ∈ malcevCube := by
  let a₀ : ℤ := ⌊g.x⌋; let b₀ : ℤ := ⌊g.y⌋; let c₀ : ℤ := -⌊g.z - (a₀ : ℝ) * g.y⌋
  have hsub : ∀ r : ℝ, r - (⌊r⌋ : ℝ) ∈ Ico (0 : ℝ) 1 := fun r ↦
    ⟨by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩
  refine ⟨⟨⟨(-a₀ : ℤ), (-b₀ : ℤ), c₀⟩, mem_intSubgroup_iff.mpr ⟨-a₀, -b₀, c₀, rfl⟩⟩, ?_, ?_⟩
  · simp only [mem_malcevCube_iff, mul_x, mul_y, mul_z, Int.cast_neg]
    exact ⟨by rw [show -↑a₀ + g.x = g.x - ↑⌊g.x⌋ by ring]; exact hsub _,
      by rw [show -↑b₀ + g.y = g.y - ↑⌊g.y⌋ by ring]; exact hsub _,
      by rw [show ↑c₀ + g.z + -↑a₀ * g.y = (g.z - ↑a₀ * g.y) - ↑⌊g.z - ↑a₀ * g.y⌋ by
        push_cast [c₀]; ring]; exact hsub _⟩
  · rintro ⟨_, hγ⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩
    obtain ⟨a, b, c, rfl⟩ := mem_intSubgroup_iff.mp hγ
    simp only [mul_x, mul_y, mul_z] at hx0 hx1 hy0 hy1 hz0 hz1
    have ha : a = -a₀ := by
      have : ⌊g.x⌋ = -a := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
    have hb : b = -b₀ := by
      have : ⌊g.y⌋ = -b := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      omega
    subst ha hb
    have hc : c = c₀ := by
      have : ⌊g.z - (a₀ : ℝ) * g.y⌋ = -c := Int.floor_eq_iff.mpr
        ⟨by push_cast at hz0 ⊢; linarith, by push_cast at hz1 ⊢; linarith⟩
      omega
    subst hc; rfl

private lemma isCompact_closure_malcevCube : IsCompact (closure malcevCube) := by
  have hsub : malcevCube ⊆ heisenbergBoxTile 1 := by
    rw [heisenbergBoxTile_def, heisenbergBoxDomain_def]
    simpa [malcevCube_def] using subset_closure
  have hK : IsCompact (heisenbergBoxTile 1) := by
    rw [heisenbergBoxTile_eq_Icc one_pos, show {g : HeisenbergGroup ℝ |
        g.x ∈ Icc (0 : ℝ) (1 : ℕ) ∧ g.y ∈ Icc (0 : ℝ) (1 : ℕ) ∧
        g.z ∈ Icc (0 : ℝ) (((1 : ℕ) : ℝ) ^ 2)} =
        homeomorphProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) by ext; simp; tauto]
    exact homeomorphProd.isClosedEmbedding.isCompact_preimage
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

private lemma isRightFundamentalDomain_malcevCube :
    IsRightFundamentalDomain intSubgroup malcevCube := by
  rw [isRightFundamentalDomain_iff]
  refine ⟨measurableSet_malcevCube, isCompact_closure_malcevCube, ?_, fun γ₁ γ₂ hne ↦ ?_⟩
  · ext x; simp only [Set.mem_mul, SetLike.mem_coe, mem_univ, iff_true]
    obtain ⟨γ, hγ, -⟩ := existsUnique_mul_mem_malcevCube x
    exact ⟨x * (γ : HeisenbergGroup ℝ), hγ, (γ : HeisenbergGroup ℝ)⁻¹, inv_mem γ.2, by group⟩
  · rcases hne with ⟨y, ⟨_, rfl, f₁, hf₁, rfl⟩, ⟨_, rfl, f₂, hf₂, heq⟩⟩
    dsimp only at heq
    have h1 : ((γ₁ : HeisenbergGroup ℝ) * f₁)⁻¹ * (γ₁ : HeisenbergGroup ℝ) ∈ malcevCube := by
      simpa [mul_assoc] using Set.mem_inv.mp hf₁
    have h2 : ((γ₁ : HeisenbergGroup ℝ) * f₁)⁻¹ * (γ₂ : HeisenbergGroup ℝ) ∈ malcevCube := by
      rw [← heq]; simpa [mul_assoc] using Set.mem_inv.mp hf₂
    exact (existsUnique_mul_mem_malcevCube _).unique h1 h2

private lemma isLeftFundamentalDomain_malcevCube :
    IsLeftFundamentalDomain intSubgroup malcevCube := by
  rw [isLeftFundamentalDomain_iff]
  refine ⟨measurableSet_malcevCube, isCompact_closure_malcevCube, ?_, fun γ₁ γ₂ hne ↦ ?_⟩
  · ext x; simp only [Set.mem_mul, SetLike.mem_coe, mem_univ, iff_true]
    obtain ⟨γ, hγ, -⟩ := existsUnique_left_mul_mem_malcevCube x
    exact ⟨(γ : HeisenbergGroup ℝ)⁻¹, inv_mem γ.2, (γ : HeisenbergGroup ℝ) * x, hγ, by group⟩
  · rcases hne with ⟨y, ⟨f₁, hf₁, _, rfl, rfl⟩, ⟨f₂, hf₂, _, rfl, heq⟩⟩
    dsimp only at heq
    have h1 : (γ₁ : HeisenbergGroup ℝ) * (f₁ * (γ₁ : HeisenbergGroup ℝ))⁻¹ ∈ malcevCube := by
      simpa [mul_assoc] using Set.mem_inv.mp hf₁
    have h2 : (γ₂ : HeisenbergGroup ℝ) * (f₁ * (γ₁ : HeisenbergGroup ℝ))⁻¹ ∈ malcevCube := by
      rw [← heq]; simpa [mul_assoc] using Set.mem_inv.mp hf₂
    exact (existsUnique_left_mul_mem_malcevCube _).unique h1 h2

/-- For every `n > 0`, `heisenbergBoxDomain n` is a strict right fundamental domain for
`heisenbergScaledLattice n`. -/
theorem isRightFundamentalDomain_heisenbergBoxDomain {n : ℕ} (hn : 0 < n) :
    IsRightFundamentalDomain (heisenbergScaledLattice n) (heisenbergBoxDomain n) := by
  have hF := isRightFundamentalDomain_malcevCube
  rw [heisenbergScaledLattice_eq_map hn, heisenbergBoxDomain_eq_image hn,
    isRightFundamentalDomain_iff]
  set e := heisenbergDilation (c := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨?_, ?_, ?_, fun γ₁ γ₂ hne ↦ ?_⟩
  · rw [show (⇑e : HeisenbergGroup ℝ → HeisenbergGroup ℝ) = ⇑e.toHomeomorph from rfl,
      e.toHomeomorph.image_eq_preimage_symm]
    exact hF.measurableSet.preimage e.symm.continuous.measurable
  · rw [show (⇑e : HeisenbergGroup ℝ → HeisenbergGroup ℝ) = ⇑e.toHomeomorph from rfl,
      ← e.toHomeomorph.image_closure]
    exact hF.isCompact_closure.image e.toHomeomorph.continuous
  · rw [Subgroup.coe_map]
    change ⇑e '' malcevCube * ⇑e '' (intSubgroup : Set (HeisenbergGroup ℝ)) = univ
    rw [← Set.image_mul e, hF.mul_coe_eq_univ]
    exact Set.image_univ_of_surjective e.surjective
  · rcases hne with ⟨y, ⟨_, rfl, u₁, hu₁, rfl⟩, ⟨_, rfl, u₂, hu₂, heq⟩⟩
    dsimp only at heq
    rcases γ₁ with ⟨_, a₁, ha₁, rfl⟩; rcases γ₂ with ⟨_, a₂, ha₂, rfl⟩
    obtain ⟨f₁, hf₁, hf₁_eq⟩ := Set.mem_inv.mp hu₁
    obtain ⟨f₂, hf₂, hf₂_eq⟩ := Set.mem_inv.mp hu₂
    have hu₁' : u₁ = e f₁⁻¹ := by rw [map_inv, hf₁_eq, inv_inv]
    have hu₂' : u₂ = e f₂⁻¹ := by rw [map_inv, hf₂_eq, inv_inv]
    rw [hu₁', hu₂'] at heq
    have heq' : a₂ * f₂⁻¹ = a₁ * f₁⁻¹ := e.injective (by simpa [map_mul] using heq)
    have hmem : a₁ * f₁⁻¹ ∈ ({a₁} * malcevCube⁻¹) ∩ ({a₂} * malcevCube⁻¹) :=
      ⟨⟨a₁, rfl, f₁⁻¹, Set.inv_mem_inv.mpr hf₁, rfl⟩,
        heq' ▸ ⟨a₂, rfl, f₂⁻¹, Set.inv_mem_inv.mpr hf₂, rfl⟩⟩
    have ha_eq : (⟨a₁, ha₁⟩ : intSubgroup) = ⟨a₂, ha₂⟩ :=
      hF.eq_of_mul_inv_inter_nonempty ⟨_, hmem⟩
    exact Subtype.ext (congrArg (fun u : intSubgroup ↦ e u) ha_eq)

/-- For every `n > 0`, `heisenbergBoxDomain n` is a strict left fundamental domain for
`heisenbergScaledLattice n`. -/
theorem isLeftFundamentalDomain_heisenbergBoxDomain {n : ℕ} (hn : 0 < n) :
    IsLeftFundamentalDomain (heisenbergScaledLattice n) (heisenbergBoxDomain n) := by
  have hF := isLeftFundamentalDomain_malcevCube
  rw [heisenbergScaledLattice_eq_map hn, heisenbergBoxDomain_eq_image hn,
    isLeftFundamentalDomain_iff]
  set e := heisenbergDilation (c := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨?_, ?_, ?_, fun γ₁ γ₂ hne ↦ ?_⟩
  · rw [show (⇑e : HeisenbergGroup ℝ → HeisenbergGroup ℝ) = ⇑e.toHomeomorph from rfl,
      e.toHomeomorph.image_eq_preimage_symm]
    exact hF.measurableSet.preimage e.symm.continuous.measurable
  · rw [show (⇑e : HeisenbergGroup ℝ → HeisenbergGroup ℝ) = ⇑e.toHomeomorph from rfl,
      ← e.toHomeomorph.image_closure]
    exact hF.isCompact_closure.image e.toHomeomorph.continuous
  · rw [Subgroup.coe_map]
    change ⇑e '' (intSubgroup : Set (HeisenbergGroup ℝ)) * ⇑e '' malcevCube = univ
    rw [← Set.image_mul e, hF.coe_mul_eq_univ]
    exact Set.image_univ_of_surjective e.surjective
  · rcases hne with ⟨y, ⟨u₁, hu₁, _, rfl, rfl⟩, ⟨u₂, hu₂, _, rfl, heq⟩⟩
    dsimp only at heq
    rcases γ₁ with ⟨_, a₁, ha₁, rfl⟩; rcases γ₂ with ⟨_, a₂, ha₂, rfl⟩
    obtain ⟨f₁, hf₁, hf₁_eq⟩ := Set.mem_inv.mp hu₁
    obtain ⟨f₂, hf₂, hf₂_eq⟩ := Set.mem_inv.mp hu₂
    have hu₁' : u₁ = e f₁⁻¹ := by rw [map_inv, hf₁_eq, inv_inv]
    have hu₂' : u₂ = e f₂⁻¹ := by rw [map_inv, hf₂_eq, inv_inv]
    rw [hu₁', hu₂'] at heq
    have heq' : f₂⁻¹ * a₂ = f₁⁻¹ * a₁ := e.injective (by simpa [map_mul] using heq)
    have hmem : f₁⁻¹ * a₁ ∈ (malcevCube⁻¹ * {a₁}) ∩ (malcevCube⁻¹ * {a₂}) :=
      ⟨⟨f₁⁻¹, Set.inv_mem_inv.mpr hf₁, a₁, rfl, rfl⟩,
        heq' ▸ ⟨f₂⁻¹, Set.inv_mem_inv.mpr hf₂, a₂, rfl, rfl⟩⟩
    have ha_eq : (⟨a₁, ha₁⟩ : intSubgroup) = ⟨a₂, ha₂⟩ :=
      hF.eq_of_inv_mul_inter_nonempty ⟨_, hmem⟩
    exact Subtype.ext (congrArg (fun u : intSubgroup ↦ e u) ha_eq)

/-- For every `n > 0`, `heisenbergBoxTile n` is a right monotile for
`TauCeti.HeisenbergGroup ℝ`. -/
theorem isRightMonotile_heisenbergBoxTile {n : ℕ} (hn : 0 < n) :
    IsRightMonotile (heisenbergBoxTile n) := by
  refine (isRightFundamentalDomain_heisenbergBoxDomain hn).isRightMonotile_closure ?_
  rw [← heisenbergBoxTile_def, interior_heisenbergBoxTile, heisenbergBoxDomain_def]
  exact fun g ⟨hx, hy, hz⟩ ↦
    ⟨Ioo_subset_Ico_self hx, Ioo_subset_Ico_self hy, Ioo_subset_Ico_self hz⟩

/-- For every `n > 0`, `heisenbergBoxTile n` is a left monotile for
`TauCeti.HeisenbergGroup ℝ`. -/
theorem isLeftMonotile_heisenbergBoxTile {n : ℕ} (hn : 0 < n) :
    IsLeftMonotile (heisenbergBoxTile n) := by
  refine (isLeftFundamentalDomain_heisenbergBoxDomain hn).isLeftMonotile_closure ?_
  rw [← heisenbergBoxTile_def, interior_heisenbergBoxTile, heisenbergBoxDomain_def]
  exact fun g ⟨hx, hy, hz⟩ ↦
    ⟨Ioo_subset_Ico_self hx, Ioo_subset_Ico_self hy, Ioo_subset_Ico_self hz⟩

/-- Topological nesting via right shift by $(\varepsilon, \varepsilon, \varepsilon)$: for all
`n : ℕ` and `0 < ε < 1`, $A_n \cdot \{(\varepsilon, \varepsilon, \varepsilon)\} \subseteq
\mathring{A}_{n+1}$. -/
theorem heisenbergBoxTile_mul_eps_subset_interior (n : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    heisenbergBoxTile n * {(⟨ε, ε, ε⟩ : HeisenbergGroup ℝ)} ⊆
      interior (heisenbergBoxTile (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : heisenbergBoxDomain 0 = ∅ := by ext g; simp [heisenbergBoxDomain_def]
    simp [heisenbergBoxTile_def, hemp]
  · rw [interior_heisenbergBoxTile]
    rintro _ ⟨g, hg, _, rfl, rfl⟩
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩ :=
      (mem_heisenbergBoxTile_iff (Nat.pos_of_ne_zero hn)).mp hg
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp; linarith, by simp; linarith⟩, ⟨?_, ?_⟩⟩
    · simp only [mul_z]
      nlinarith
    · simp only [mul_z]
      push_cast
      nlinarith

/-- The sequence `fun n ↦ heisenbergBoxTile (n + 1)` is a strong Følner sequence on
`TauCeti.HeisenbergGroup ℝ`. -/
theorem isStrongFolnerNet_heisenbergBoxTile :
    IsStrongFolnerNet haarMeasure (fun n : ℕ ↦ heisenbergBoxTile (n + 1)) := by
  have hpos : ∀ n : ℕ, heisenbergBoxTile (n + 1) ∈ posCompactSets haarMeasure := fun n ↦
    ⟨(isRightMonotile_heisenbergBoxTile (Nat.succ_pos n)).isCompact, by
      rw [haarMeasure_heisenbergBoxTile]
      exact ENNReal.ofReal_pos.mpr (by positivity)⟩
  rw [isStrongFolnerNet_iff]
  refine ⟨hpos, fun K hK ↦ ?_⟩
  let normH : HeisenbergGroup ℝ → ℝ := fun u ↦ |u.x| + |u.y| + |u.z|
  have hcont : Continuous normH := by fun_prop
  obtain ⟨M, hM⟩ := (hK.1.inv.image hcont).bddAbove
  let R : ℝ := max M 1
  have hR1 : (1 : ℝ) ≤ R := le_max_right M 1
  have hR_pos : (0 : ℝ) < R := zero_lt_one.trans_le hR1
  have hKinv_bound : ∀ u ∈ K⁻¹, |u.x| ≤ R ∧ |u.y| ≤ R ∧ |u.z| ≤ R := fun u hu ↦ by
    have huM : |u.x| + |u.y| + |u.z| ≤ R := (hM ⟨u, hu, rfl⟩).trans (le_max_left M 1)
    have hx := abs_nonneg u.x; have hy := abs_nonneg u.y; have hz := abs_nonneg u.z
    exact ⟨by linarith, by linarith, by linarith⟩
  have hlim : IsNetLimit (fun n : ℕ ↦ ENNReal.ofReal (24 * R / ((n : ℝ) + 1))) 0 := by
    rw [isNetLimit_iff_tendsto]
    have ht : Tendsto (fun n : ℕ ↦ (24 * R) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((24 * R) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv, mul_zero] using ENNReal.tendsto_ofReal ht
  rw [isNetLimit_iff_tendsto] at hlim ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨⌈4 * R⌉₊, fun n hn ↦ ?_⟩)
  let L : ℝ := (n : ℝ) + 1
  have h4RL : 4 * R ≤ L := (Nat.le_ceil (4 * R)).trans ((Nat.cast_le.mpr hn).trans (by linarith))
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  let Outer : Set (HeisenbergGroup ℝ) :=
    {w | w.x ∈ Icc (-R) (L + R) ∧ w.y ∈ Icc (-R) (L + R) ∧
      w.z ∈ Icc (-R * (L + 1)) (L ^ 2 + R * (L + 1))}
  let Inner : Set (HeisenbergGroup ℝ) :=
    {w | w.x ∈ Ioo R (L - R) ∧ w.y ∈ Ioo R (L - R) ∧
      w.z ∈ Ioo (R * (L + 1)) (L ^ 2 - R * (L + 1))}
  have hInner_sub_Outer : Inner ⊆ Outer := fun w ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hbd_sub : strongFolnerBoundary K (heisenbergBoxTile (n + 1)) ⊆ Outer \ Inner := by
    rw [strongFolnerBoundary_def]
    rintro w ⟨⟨u, hu, a, ha, rfl⟩, hwAc⟩
    obtain ⟨hux, huy, huz⟩ := hKinv_bound u hu
    obtain ⟨⟨hax0, haxL⟩, ⟨hay0, hayL⟩, ⟨haz0, hazL⟩⟩ :=
      (mem_heisenbergBoxTile_iff (Nat.succ_pos n)).mp ha
    have hL_eq : ((n + 1 : ℕ) : ℝ) = L := by push_cast [L]; rfl
    rw [hL_eq] at haxL hayL hazL
    obtain ⟨hux0, hux1⟩ := abs_le.mp hux
    obtain ⟨huy0, huy1⟩ := abs_le.mp huy
    obtain ⟨huz0, huz1⟩ := abs_le.mp huz
    refine ⟨⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp; nlinarith, by simp; nlinarith⟩⟩, fun hwIn ↦ ?_⟩
    rcases hwAc with ⟨v, hv, b, hbAc, heq⟩
    obtain ⟨hvx, hvy, hvz⟩ := hKinv_bound v hv
    obtain ⟨hvx0, hvx1⟩ := abs_le.mp hvx
    obtain ⟨hvy0, hvy1⟩ := abs_le.mp hvy
    obtain ⟨hvz0, hvz1⟩ := abs_le.mp hvz
    obtain ⟨⟨hwx0, hwx1⟩, ⟨hwy0, hwy1⟩, ⟨hwz0, hwz1⟩⟩ := hwIn
    have hwx_eq : v.x + b.x = (u * a).x := congrArg HeisenbergGroup.x heq
    have hwy_eq : v.y + b.y = (u * a).y := congrArg HeisenbergGroup.y heq
    have hwz_eq : v.z + b.z + v.x * b.y = (u * a).z := congrArg HeisenbergGroup.z heq
    have hby0 : 0 ≤ b.y := by linarith
    have hbyL : b.y ≤ L := by linarith
    have hb_mem : b ∈ heisenbergBoxTile (n + 1) := by
      rw [mem_heisenbergBoxTile_iff (Nat.succ_pos n), hL_eq]
      exact ⟨⟨by linarith, by linarith⟩, ⟨hby0, hbyL⟩, ⟨by nlinarith, by nlinarith⟩⟩
    exact hbAc hb_mem
  have hInner_meas : MeasurableSet Inner := by
    rw [show Inner = homeomorphProd ⁻¹' (Ioo R (L - R) ×ˢ Ioo R (L - R) ×ˢ
        Ioo (R * (L + 1)) (L ^ 2 - R * (L + 1))) by ext; simp [Inner]]
    exact (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).preimage
      homeomorphProd.continuous.measurable
  have hmOuter : haarMeasure Outer =
      ENNReal.ofReal ((L + 2 * R) ^ 2 * (L ^ 2 + 2 * R * (L + 1))) := by
    rw [haarMeasure_box measurableSet_Icc measurableSet_Icc measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1; ring
  have hmInner : haarMeasure Inner =
      ENNReal.ofReal ((L - 2 * R) ^ 2 * (L ^ 2 - 2 * R * (L + 1))) := by
    rw [haarMeasure_box measurableSet_Ioo measurableSet_Ioo measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1; ring
  have hmDiff : haarMeasure (Outer \ Inner) = ENNReal.ofReal
      ((L + 2 * R) ^ 2 * (L ^ 2 + 2 * R * (L + 1)) -
        (L - 2 * R) ^ 2 * (L ^ 2 - 2 * R * (L + 1))) := by
    rw [measure_sdiff hInner_sub_Outer hInner_meas.nullMeasurableSet
        (hmInner.trans_lt ENNReal.ofReal_lt_top).ne, hmOuter, hmInner,
      ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) (by nlinarith))]
  have hmTile : haarMeasure (heisenbergBoxTile (n + 1)) = ENNReal.ofReal (L ^ 4) := by
    rw [haarMeasure_heisenbergBoxTile]; push_cast [L]; rfl
  have hpoly : (L + 2 * R) ^ 2 * (L ^ 2 + 2 * R * (L + 1)) -
      (L - 2 * R) ^ 2 * (L ^ 2 - 2 * R * (L + 1)) ≤ 24 * R * L ^ 3 := by
    have hRL2 : 16 * R ^ 2 ≤ L ^ 2 := by nlinarith
    have hL23 : L ^ 2 ≤ L ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hRL2 hR_pos.le,
      mul_le_mul_of_nonneg_left hL23 hR_pos.le]
  calc haarMeasure (strongFolnerBoundary K (heisenbergBoxTile (n + 1))) /
        haarMeasure (heisenbergBoxTile (n + 1))
      ≤ haarMeasure (Outer \ Inner) / haarMeasure (heisenbergBoxTile (n + 1)) :=
        ENNReal.div_le_div_right (measure_mono hbd_sub) _
    _ = ENNReal.ofReal (((L + 2 * R) ^ 2 * (L ^ 2 + 2 * R * (L + 1)) -
          (L - 2 * R) ^ 2 * (L ^ 2 - 2 * R * (L + 1))) / L ^ 4) := by
        rw [hmDiff, hmTile, ENNReal.ofReal_div_of_pos (by positivity)]
    _ ≤ ENNReal.ofReal (24 * R / L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_div_iff₀ (by positivity) hL_pos]
        have hmul := mul_le_mul_of_nonneg_right hpoly hL_pos.le
        linarith [show 24 * R * L ^ 3 * L = 24 * R * L ^ 4 by ring]

/-- The sequence `fun n ↦ heisenbergBoxTile (n + 1)` is a monotile Følner sequence on
`TauCeti.HeisenbergGroup ℝ`. -/
theorem isMonotileFolnerSeq_heisenbergBoxTile :
    IsMonotileFolnerSeq haarMeasure (fun n : ℕ ↦ heisenbergBoxTile (n + 1)) :=
  ⟨isStrongFolnerNet_heisenbergBoxTile.isFolnerNet,
    fun n ↦ isRightMonotile_heisenbergBoxTile (Nat.succ_pos n)⟩

/-- The sequence `fun n ↦ heisenbergBoxTile (n + 1)` is a topologically nested monotile Følner
sequence on `TauCeti.HeisenbergGroup ℝ`. -/
theorem isTopologicallyNestedMonotileSeq_heisenbergBoxTile :
    IsTopologicallyNestedMonotileSeq haarMeasure (fun n : ℕ ↦ heisenbergBoxTile (n + 1)) :=
  isTopologicallyNestedMonotileSeq_iff_mul_subset_interior.mpr
    ⟨isMonotileFolnerSeq_heisenbergBoxTile, fun n ↦
      ⟨⟨1 / 2, 1 / 2, 1 / 2⟩,
        heisenbergBoxTile_mul_eps_subset_interior (n + 1) (by norm_num) (by norm_num)⟩⟩

/-- The real Heisenberg group `TauCeti.HeisenbergGroup ℝ` is amenable. -/
theorem amenable_heisenbergGroup : Amenable (HeisenbergGroup ℝ) :=
  isStrongFolnerNet_heisenbergBoxTile.isFolnerNet.amenable

end HeisenbergExample

/-! ### 3. Interior limit, finite box decomposition, and box-decomposition Leptin bound -/

section BoxDecompositionProof

/-- For any closed subset `S ⊆ G`, any `s : G`, and any unit neighborhood `U ∈ 𝓝 (1 : G)`,
`(S * {s}) \ (interior S * {s}) = frontier S * {s}` and
`frontier S * {s} ⊆ strongFolnerBoundary U (S * {s})`. -/
theorem sdiff_interior_mul_singleton_subset_strongFolnerBoundary {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {S U : Set G} (hSc : IsClosed S)
    (hU : U ∈ 𝓝 (1 : G)) (s : G) :
    (S * {s}) \ (interior S * {s}) = frontier S * {s} ∧
      frontier S * {s} ⊆ strongFolnerBoundary U (S * {s}) := by
  have hmul : ∀ T : Set G, T * ({s} : Set G) = (Homeomorph.mulRight s) '' T := fun T ↦ by
    ext x; simp
  have hsdiff : (S * {s}) \ (interior S * {s}) = frontier S * {s} := by
    rw [hmul S, hmul (interior S), hmul (frontier S),
      ← Set.image_sdiff (Homeomorph.mulRight s).injective, ← hSc.frontier_eq]
  refine ⟨hsdiff, ?_⟩
  rw [hmul (frontier S), (Homeomorph.mulRight s).image_frontier, ← hmul S]
  intro g hg
  rw [frontier_eq_closure_inter_closure] at hg
  rw [mem_strongFolnerBoundary_iff]
  have hUg : U * {g} ∈ 𝓝 g := by
    have hpre : U * {g} = {y : G | y * g⁻¹ ∈ U} := by
      ext y; simp only [Set.mem_mul, mem_singleton_iff, exists_eq_left]
      exact ⟨fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa using hu, fun hy ↦ ⟨y * g⁻¹, hy, by group⟩⟩
    rw [hpre]
    exact (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
  exact ⟨by simpa [inter_comm] using mem_closure_iff_nhds.mp hg.1 _ hUg,
    by simpa [inter_comm] using mem_closure_iff_nhds.mp hg.2 _ hUg⟩

private lemma netLiminf_and_netLimsup_eq_of_sandwich {ι : Type*} [Preorder ι]
    [IsDirected ι (· ≤ ·)] {x y z : ι → ℝ≥0∞} (hyx : ∀ i, y i ≤ x i)
    (hxyz : ∀ i, x i ≤ y i + z i) (hz : IsNetLimit z 0) :
    netLiminf y = netLiminf x ∧ netLimsup y = netLimsup x := by
  have hinf_le : netLiminf y ≤ netLiminf x := by
    rw [netLiminf_def, netLiminf_def]; exact iSup_mono fun _ ↦ iInf_mono fun j ↦ hyx j.1
  have hsup_le : netLimsup y ≤ netLimsup x := by
    rw [netLimsup_def, netLimsup_def]; exact iInf_mono fun _ ↦ iSup_mono fun j ↦ hyx j.1
  have hinf_ge : netLiminf x ≤ netLiminf y := by
    by_cases htop : netLiminf y = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨i₀, hi₀⟩ := (isNetLimit_def _ _).mp hz (Iio (ε : ℝ≥0∞))
        (Iio_mem_nhds (ENNReal.coe_pos.mpr hε))
      rw [netLiminf_def]
      refine iSup_le fun i₁ ↦ ?_
      obtain ⟨i₂, hi₀₂, hi₁₂⟩ := exists_ge_ge i₀ i₁
      have hstep1 : (⨅ j : {j // i₁ ≤ j}, x j.1) ≤ ⨅ j : {j // i₂ ≤ j}, x j.1 :=
        le_iInf fun j ↦ iInf_le (fun k : {k // i₁ ≤ k} ↦ x k.1) ⟨j.1, hi₁₂.trans j.2⟩
      have hstep2 : (⨅ j : {j // i₂ ≤ j}, x j.1) ≤ (⨅ j : {j // i₂ ≤ j}, y j.1) + ε := by
        rw [← tsub_le_iff_right]
        exact le_iInf fun j ↦ tsub_le_iff_right.mpr <|
          ((iInf_le (fun k : {k // i₂ ≤ k} ↦ x k.1) j).trans (hxyz j.1)).trans
            (add_le_add le_rfl (hi₀ j.1 (hi₀₂.trans j.2)).le)
      refine hstep1.trans (hstep2.trans (add_le_add ?_ le_rfl))
      rw [netLiminf_def]
      exact le_iSup (fun k ↦ ⨅ j : {j // k ≤ j}, y j.1) i₂
  have hsup_ge : netLimsup x ≤ netLimsup y := by
    by_cases htop : netLimsup y = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨i₀, hi₀⟩ := (isNetLimit_def _ _).mp hz (Iio (ε : ℝ≥0∞))
        (Iio_mem_nhds (ENNReal.coe_pos.mpr hε))
      rw [← tsub_le_iff_right, netLimsup_def y]
      refine le_iInf fun k ↦ tsub_le_iff_right.mpr ?_
      obtain ⟨i₂, hi₀₂, hk₂⟩ := exists_ge_ge i₀ k
      have hstep1 : netLimsup x ≤ ⨆ j : {j // i₂ ≤ j}, x j.1 := by
        rw [netLimsup_def]; exact iInf_le (fun i ↦ ⨆ j : {j // i ≤ j}, x j.1) i₂
      have hstep2 : (⨆ j : {j // i₂ ≤ j}, x j.1) ≤ (⨆ j : {j // k ≤ j}, y j.1) + ε :=
        iSup_le fun j ↦ (hxyz j.1).trans <| add_le_add
          (le_iSup (fun m : {m // k ≤ m} ↦ y m.1) ⟨j.1, hk₂.trans j.2⟩)
          (hi₀ j.1 (hi₀₂.trans j.2)).le
      exact hstep1.trans hstep2
  exact ⟨le_antisymm hinf_le hinf_ge, le_antisymm hsup_le hsup_ge⟩

section UnimodularBoxDecomp

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Along any strong Følner net `A : ι → Set G` on a unimodular locally compact Hausdorff Borel
group, replacing `A i` by `interior (A i)` preserves `lowerNetBeurlingDensity` (as well as the
corresponding `netLimsup`). -/
theorem netLiminf_iInf_interior_div_eq_lowerNetBeurlingDensity [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    {ν : Measure G} (hν : IsUpperTranslationBounded ν) {A : ι → Set G}
    (hA : IsStrongFolnerNet m A) :
    netLiminf (fun i ↦ (⨅ s : G, ν (interior (A i) * {s})) / m (A i)) =
      lowerNetBeurlingDensity m ν A ∧
    netLimsup (fun i ↦ (⨅ s : G, ν (interior (A i) * {s})) / m (A i)) =
      netLimsup (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) := by
  obtain ⟨hApos, -⟩ := isStrongFolnerNet_iff.mp hA
  obtain ⟨U, hU, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
  have hUc : U ∈ compactSets G :=
    symmUnitCompactSets_subset_compactSets hU.mem_symmUnitCompactSets
  have h1c : {(1 : G)} ∈ compactSets G := ⟨isCompact_singleton, singleton_nonempty 1⟩
  have hbd_lim : IsNetLimit
      (fun i ↦ ⨆ s : G, ν (strongFolnerBoundary U (A i * {s})) / m (A i)) 0 := by
    simpa only [singleton_mul, one_mul, image_id'] using
      isNetLimit_iSup_strongFolnerBoundary_of_isUpperTranslationBounded m hν hA hUc h1c
  rw [lowerNetBeurlingDensity_def]
  refine netLiminf_and_netLimsup_eq_of_sandwich
    (fun i ↦ ENNReal.div_le_div_right
      (iInf_mono fun s ↦ measure_mono (mul_subset_mul_right interior_subset)) _)
    (fun i ↦ ?_) hbd_lim
  have hm0 : m (A i) ≠ 0 := (hApos i).2.ne'
  have hmtop : m (A i) ≠ ⊤ := (hApos i).1.measure_lt_top.ne
  rw [ENNReal.iInf_div_of_ne hm0 hmtop, ENNReal.iInf_div_of_ne hm0 hmtop, ← tsub_le_iff_right]
  refine le_iInf fun s ↦ tsub_le_iff_right.mpr ?_
  have hcov : A i * {s} ⊆ (interior (A i) * {s}) ∪ strongFolnerBoundary U (A i * {s}) := by
    intro x hx
    by_cases hxint : x ∈ interior (A i) * {s}
    · exact Or.inl hxint
    · have hfr := sdiff_interior_mul_singleton_subset_strongFolnerBoundary
        (hApos i).1.isClosed hU.2.2 s
      exact Or.inr (hfr.2 (hfr.1 ▸ ⟨hx, hxint⟩))
  calc (⨅ t : G, ν (A i * {t}) / m (A i))
      ≤ ν (A i * {s}) / m (A i) := iInf_le _ s
    _ ≤ (ν (interior (A i) * {s}) + ν (strongFolnerBoundary U (A i * {s}))) / m (A i) :=
        ENNReal.div_le_div_right ((measure_mono hcov).trans (measure_union_le _ _)) _
    _ = ν (interior (A i) * {s}) / m (A i) +
          ν (strongFolnerBoundary U (A i * {s})) / m (A i) := ENNReal.add_div
    _ ≤ ν (interior (A i) * {s}) / m (A i) +
          ⨆ t : G, ν (strongFolnerBoundary U (A i * {t})) / m (A i) :=
        add_le_add le_rfl
          (le_iSup (fun t : G ↦ ν (strongFolnerBoundary U (A i * {t})) / m (A i)) s)

/-- Net convergence of `(⨅ s : G, ν (interior (A i) * {s})) / m (A i)` is equivalent to net
convergence of `(⨅ s : G, ν (A i * {s})) / m (A i)` to the same limit. -/
theorem isNetLimit_iInf_interior_div_iff [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) {A : ι → Set G} (hA : IsStrongFolnerNet m A) (d : ℝ≥0∞) :
    IsNetLimit (fun i ↦ (⨅ s : G, ν (interior (A i) * {s})) / m (A i)) d ↔
      IsNetLimit (fun i ↦ (⨅ s : G, ν (A i * {s})) / m (A i)) d := by
  obtain ⟨hinf, hsup⟩ := netLiminf_iInf_interior_div_eq_lowerNetBeurlingDensity m hν hA
  rw [lowerNetBeurlingDensity_def] at hinf
  rw [isNetLimit_iff_netLiminf_eq_and_netLimsup_eq, isNetLimit_iff_netLiminf_eq_and_netLimsup_eq,
    hinf, hsup]

omit [BorelSpace G] in
/-- Along any strong Følner net `A : ι → Set G` on a locally compact Hausdorff Borel group,
`interior (A i)` is eventually nonempty. -/
theorem IsStrongFolnerNet.eventually_interior_nonempty [Preorder ι] {m : Measure G}
    [m.IsHaarMeasure] {A : ι → Set G} (hA : IsStrongFolnerNet m A) :
    ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → (interior (A i)).Nonempty := by
  obtain ⟨hApos, hAlim⟩ := isStrongFolnerNet_iff.mp hA
  obtain ⟨U, hU, -⟩ := exists_isCompactSymmNhdsOne_subset (univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
  have hUc : U ∈ compactSets G :=
    symmUnitCompactSets_subset_compactSets hU.mem_symmUnitCompactSets
  obtain ⟨i₀, hi₀⟩ := (isNetLimit_def _ _).mp (hAlim U hUc) (Iio 1) (Iio_mem_nhds zero_lt_one)
  refine ⟨i₀, fun i hi ↦ nonempty_iff_ne_empty.mpr fun hemp ↦ ?_⟩
  have hfr := sdiff_interior_mul_singleton_subset_strongFolnerBoundary
    (hApos i).1.isClosed hU.2.2 1
  have hsub : A i ⊆ strongFolnerBoundary U (A i) := by
    have h1 := hfr.1 ▸ hfr.2
    simpa [hemp, mul_singleton] using h1
  have hlt := hi₀ i hi
  rw [mem_Iio] at hlt
  have hge : (1 : ℝ≥0∞) ≤ m (strongFolnerBoundary U (A i)) / m (A i) := by
    rw [← ENNReal.div_self (hApos i).2.ne' (hApos i).1.measure_lt_top.ne]
    exact ENNReal.div_le_div_right (measure_mono hsub) _
  exact hlt.not_ge hge

omit [LocallyCompactSpace G] [T2Space G] in
/-- Repaired finite monotile box decomposition: if `M ⊆ G` is a right monotile with nonempty
interior on a unimodular locally compact Hausdorff Borel group and `A ⊆ G` is compact, there
exists a finite set `I : Finset G` such that the open translates `{interior M * {s}}_{s ∈ I}` are
pairwise disjoint, `A ⊆ ⋃ s ∈ I, M * {s}`, `(⋃ s ∈ I, interior M * {s}) ⊆ ⋃ s ∈ I, M * {s}`, and
`(⋃ s ∈ I, M * {s}) ⊆ (M * M⁻¹) * A`. -/
theorem IsRightMonotile.exists_finset_box_decomposition (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {M A : Set G} (hM : IsRightMonotile M)
    (hMint : (interior M).Nonempty) (hAc : IsCompact A) :
    ∃ I : Finset G,
      ((I : Set G).Pairwise fun s t ↦ Disjoint (interior M * {s}) (interior M * {t})) ∧
      A ⊆ (⋃ s ∈ I, M * {s}) ∧
      (⋃ s ∈ I, interior M * {s}) ⊆ (⋃ s ∈ I, M * {s}) ∧
      (⋃ s ∈ I, M * {s}) ⊆ (M * M⁻¹) * A := by
  obtain ⟨hMc, T, -, hMT, hTdisj⟩ := hM
  let S : Set G := {s ∈ T | (M * {s} ∩ A).Nonempty}
  have hS_sub_KA : ∀ s ∈ S, M * {s} ⊆ (M * M⁻¹) * A := by
    intro s hs x hx
    obtain ⟨-, -, ⟨m₀, hm₀, s₀, hs₀, rfl⟩, haA⟩ := hs
    obtain ⟨m₁, hm₁, s₁, hs₁, rfl⟩ := hx
    rw [mem_singleton_iff] at hs₀ hs₁
    rw [hs₀] at haA
    rw [hs₁]
    exact ⟨m₁ * m₀⁻¹, ⟨m₁, hm₁, m₀⁻¹, Set.inv_mem_inv.mpr hm₀, rfl⟩, m₀ * s, haA, by group⟩
  have hMint_pos : 0 < m (interior M) := isOpen_interior.measure_pos m hMint
  have hMint_lt : m (interior M) < ⊤ :=
    (measure_mono interior_subset).trans_lt hMc.measure_lt_top
  have hKAc : IsCompact ((M * M⁻¹) * A) := (hMc.mul hMc.inv).mul hAc
  have hS_fin : S.Finite := by
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt
      (ENNReal.div_ne_top (hKAc.measure_lt_top (μ := m)).ne hMint_pos.ne')
    by_contra hinf
    obtain ⟨F, hFS, rfl⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hFdisj : (F : Set G).PairwiseDisjoint fun s ↦ interior M * {s} :=
      hTdisj.mono (hFS.trans (sep_subset _ _))
    have hFmeas : ∀ s ∈ F, MeasurableSet (interior M * {s}) := fun s _ ↦ by
      have hopen : IsOpen (interior M * {s}) := by
        simpa [Set.mul_singleton] using (Homeomorph.mulRight s).isOpenMap _ isOpen_interior
      exact hopen.measurableSet
    have hFsub : (⋃ s ∈ F, interior M * {s}) ⊆ (M * M⁻¹) * A :=
      iUnion₂_subset fun s hs ↦
        (mul_subset_mul_right interior_subset).trans (hS_sub_KA s (hFS hs))
    have hle : (F.card : ℝ≥0∞) * m (interior M) ≤ m ((M * M⁻¹) * A) := by
      have hsum : m (⋃ s ∈ F, interior M * {s}) = (F.card : ℝ≥0∞) * m (interior M) := by
        rw [measure_biUnion_finset hFdisj hFmeas]
        simp_rw [measure_mul_singleton m (interior M), Finset.sum_const, nsmul_eq_mul]
      exact hsum ▸ measure_mono hFsub
    have hlt : m ((M * M⁻¹) * A) < (F.card : ℝ≥0∞) * m (interior M) :=
      (ENNReal.div_lt_iff (Or.inl hMint_pos.ne') (Or.inl hMint_lt.ne)).mp hN
    exact hlt.not_ge hle
  refine ⟨hS_fin.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa [hS_fin.coe_toFinset] using hTdisj.mono (sep_subset T _)
  · intro a ha
    obtain ⟨x, hxM, s, hsT, rfl⟩ := Set.mem_mul.mp (hMT ▸ mem_univ a)
    have hsS : s ∈ S := ⟨hsT, ⟨x * s, ⟨x, hxM, s, rfl, rfl⟩, ha⟩⟩
    exact mem_biUnion (hS_fin.mem_toFinset.mpr hsS) ⟨x, hxM, s, rfl, rfl⟩
  · exact iUnion₂_mono fun s _ ↦ mul_subset_mul_right interior_subset
  · exact iUnion₂_subset fun s hs ↦ hS_sub_KA s (hS_fin.mem_toFinset.mp hs)

/-- Box-decomposition proof of $B^-_{\mathcal{A}} \le L^-_\nu$: on a unimodular locally compact
Hausdorff Borel group `G`, for any upper translation bounded measure `ν` and any monotile strong
Følner sequence `A : ℕ → Set G`, `lowerNetBeurlingDensity m ν A ≤ lowerLeptinDensity m ν`. -/
theorem lowerNetBeurlingDensity_le_lowerLeptinDensity_of_monotile (m : Measure G)
    [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G} (hν : IsUpperTranslationBounded ν)
    {A : ℕ → Set G} (hMono : IsMonotileFolnerSeq m A) (hStrong : IsStrongFolnerNet m A) :
    lowerNetBeurlingDensity m ν A ≤ lowerLeptinDensity m ν := by
  set b : ℝ≥0∞ := lowerNetBeurlingDensity m ν A
  have hStrong_pos := (isStrongFolnerNet_iff.mp hStrong).1
  by_cases hltop : lowerLeptinDensity m ν = ⊤
  · rw [hltop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hltop ↦ ?_
  rw [← tsub_le_iff_right]
  by_cases hbε : b ≤ (ε : ℝ≥0∞)
  · exact (tsub_eq_zero_of_le hbε).trans_le bot_le
  push Not at hbε
  have hb_top : b ≠ ⊤ :=
    (((lowerNetBeurlingDensity_le_lowerNetDensity m ν A).trans
      ((lowerNetDensity_le_upperNetDensity m ν A).trans
        (upperNetDensity_le_upperNetBeurlingDensity m ν A))).trans_lt
      (upperNetBeurlingDensity_lt_top_of_isUpperTranslationBounded hν hStrong)).ne
  have hb_int : b = netLiminf (fun n ↦ (⨅ s : G, ν (interior (A n) * {s})) / m (A n)) :=
    (netLiminf_iInf_interior_div_eq_lowerNetBeurlingDensity m hν hStrong).1.symm
  have hsub_lt : b - ε < netLiminf (fun n ↦ (⨅ s : G, ν (interior (A n) * {s})) / m (A n)) := by
    rw [← hb_int]
    exact ENNReal.sub_lt_self hb_top ((zero_le (a := (ε : ℝ≥0∞))).trans_lt hbε).ne'
      (ENNReal.coe_pos.mpr hε).ne'
  rw [netLiminf_def, lt_iSup_iff] at hsub_lt
  obtain ⟨N₁, hN₁⟩ := hsub_lt
  obtain ⟨N₂, hN₂⟩ := hStrong.eventually_interior_nonempty
  let n : ℕ := max N₁ N₂
  have hn_int : (interior (A n)).Nonempty := hN₂ n (le_max_right N₁ N₂)
  have hbound : ∀ s : G, m (A n) * (b - ε) ≤ ν (interior (A n) * {s}) := fun s ↦ by
    have hdiv : b - ε ≤ ν (interior (A n) * {s}) / m (A n) :=
      hN₁.le.trans <| (iInf_le (fun j : {j // N₁ ≤ j} ↦
        (⨅ t : G, ν (interior (A j.1) * {t})) / m (A j.1)) ⟨n, le_max_left N₁ N₂⟩).trans <|
        ENNReal.div_le_div_right (iInf_le _ s) _
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (hStrong_pos n).2.ne')
      (Or.inl (hStrong_pos n).1.measure_lt_top.ne)).mp hdiv
  let K : Set G := A n * (A n)⁻¹
  have hAn_comp : A n ∈ compactSets G := posCompactSets_subset_compactSets m (hStrong_pos n)
  have hKc : K ∈ compactSets G := mul_mem_compactSets hAn_comp (inv_mem_compactSets hAn_comp)
  rw [lowerLeptinDensity_def]
  refine le_trans ?_ (le_biSup (fun K' ↦ ⨅ E ∈ posCompactSets m, ν (K' * E) / m E) hKc)
  refine le_iInf₂ fun E hE ↦ ?_
  obtain ⟨I, hIdisj, hEcov, hBsubA, hAsubKE⟩ :=
    (hMono.isRightMonotile n).exists_finset_box_decomposition m hn_int hE.1
  have hopen_meas : ∀ s : G, MeasurableSet (interior (A n) * {s}) := fun s ↦ by
    have hopen : IsOpen (interior (A n) * {s}) := by
      simpa [Set.mul_singleton] using (Homeomorph.mulRight s).isOpenMap _ isOpen_interior
    exact hopen.measurableSet
  have hchain : m E * (b - ε) ≤ ν (K * E) :=
    calc m E * (b - ε)
        ≤ m (⋃ s ∈ I, A n * {s}) * (b - ε) := mul_le_mul_left (measure_mono hEcov) _
      _ ≤ (∑ s ∈ I, m (A n * {s})) * (b - ε) :=
          mul_le_mul_left (measure_biUnion_finset_le I _) _
      _ = ((I.card : ℝ≥0∞) * m (A n)) * (b - ε) := by
          simp_rw [measure_mul_singleton m (A n), Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _s ∈ I, m (A n) * (b - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ s ∈ I, ν (interior (A n) * {s}) := Finset.sum_le_sum fun s _ ↦ hbound s
      _ = ν (⋃ s ∈ I, interior (A n) * {s}) :=
          (measure_biUnion_finset hIdisj fun s _ ↦ hopen_meas s).symm
      _ ≤ ν (K * E) := measure_mono (hBsubA.trans hAsubKE)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hE.2.ne') (Or.inl hE.1.measure_lt_top.ne), mul_comm]
  exact hchain

/-- Specialization of `lowerNetBeurlingDensity_le_lowerLeptinDensity_of_monotile` to topologically
nested monotile strong Følner sequences. -/
theorem IsTopologicallyNestedMonotileSeq.lowerNetBeurlingDensity_le_lowerLeptinDensity
    {m : Measure G} [m.IsHaarMeasure] [m.IsMulRightInvariant] {ν : Measure G}
    (hν : IsUpperTranslationBounded ν) {A : ℕ → Set G}
    (hNest : IsTopologicallyNestedMonotileSeq m A) (hStrong : IsStrongFolnerNet m A) :
    lowerNetBeurlingDensity m ν A ≤ lowerLeptinDensity m ν :=
  lowerNetBeurlingDensity_le_lowerLeptinDensity_of_monotile m hν hNest.isMonotileFolnerSeq hStrong

end UnimodularBoxDecomp

end BoxDecompositionProof

/-! ### 4. Counterexample on `Multiplicative ℝ` to literal disjoint-interior covering -/

section DisjointInteriorCoverCounterexample

private def ofAddHomeomorph : ℝ ≃ₜ Multiplicative ℝ where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma interior_ofAdd_image_Icc (a b : ℝ) :
    interior (Multiplicative.ofAdd '' Icc a b) = Multiplicative.ofAdd '' Ioo a b := by
  change interior (ofAddHomeomorph '' Icc a b) = ofAddHomeomorph '' Ioo a b
  rw [← ofAddHomeomorph.image_interior, interior_Icc]

private lemma ofAdd_image_mul_singleton (S : Set ℝ) (s : Multiplicative ℝ) :
    (Multiplicative.ofAdd '' S) * {s} =
      Multiplicative.ofAdd '' ((· + Multiplicative.toAdd s) '' S) := by
  ext x
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, b, hb, rfl⟩
    rw [mem_singleton_iff] at hb
    rw [hb]
    exact ⟨r + Multiplicative.toAdd s, ⟨r, hr, rfl⟩, by rw [ofAdd_add, ofAdd_toAdd]⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨Multiplicative.ofAdd r, ⟨r, hr, rfl⟩, s, rfl,
      by dsimp only; rw [ofAdd_add, ofAdd_toAdd]⟩

/-- Genuine-carrier counterexample on `Multiplicative ℝ` showing that while
`Aseq n = Multiplicative.ofAdd '' Icc 0 (n + 1)` is a topologically nested monotile strong Følner
sequence on a $\sigma$-compact amenable unimodular locally compact Hausdorff Borel group and
`ν = m` is a Delone (hence upper translation bounded) measure, for every `n : ℕ` the compact set
`Multiplicative.ofAdd '' Icc 0 (n + 2) ∈ posCompactSets m` cannot be covered by any finite family
of pairwise disjoint right translates of `interior (Aseq n)`. -/
theorem not_exists_pairwiseDisjoint_interior_cover_real :
    let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
    let Aseq : ℕ → Set (Multiplicative ℝ) := fun n ↦ Multiplicative.ofAdd '' Icc (0 : ℝ) (n + 1)
    SigmaCompactSpace (Multiplicative ℝ) ∧
    Amenable (Multiplicative ℝ) ∧
    m.IsHaarMeasure ∧
    m.IsMulRightInvariant ∧
    IsDeloneMeasure m ∧
    IsStrongFolnerNet m Aseq ∧
    IsTopologicallyNestedMonotileSeq m Aseq ∧
    ∀ n : ℕ, Multiplicative.ofAdd '' Icc (0 : ℝ) (n + 2) ∈ posCompactSets m ∧
      ¬ ∃ I : Finset (Multiplicative ℝ),
        ((I : Set (Multiplicative ℝ)).Pairwise fun s t ↦
          Disjoint (interior (Aseq n) * {s}) (interior (Aseq n) * {t})) ∧
        Multiplicative.ofAdd '' Icc (0 : ℝ) (n + 2) ⊆
          ⋃ s ∈ I, interior (Aseq n) * {s} := by
  dsimp only
  let m : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd (volume : Measure ℝ)
  let Aseq : ℕ → Set (Multiplicative ℝ) := fun n ↦ Multiplicative.ofAdd '' Icc (0 : ℝ) (n + 1)
  have hm_eq : m = ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) := by
    ext S hS; exact Measure.map_apply (show Measurable Multiplicative.ofAdd from measurable_id) hS
  have hm_apply : ∀ S : Set ℝ, m (Multiplicative.ofAdd '' S) = volume S := fun S ↦ by
    rw [hm_eq]; change (volume : Measure ℝ) (id '' S) = volume S; rw [image_id]
  have hhaar : m.IsHaarMeasure := by
    rw [hm_eq]
    exact (inferInstance : Measure.IsHaarMeasure (G := Multiplicative ℝ) (volume : Measure ℝ))
  have hright : m.IsMulRightInvariant := by
    rw [hm_eq]
    refine ⟨fun g ↦ ?_⟩
    simp_rw [mul_comm]
    exact
      (TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure ℝ)).map_mul_left_eq_self g
  have hsig : SigmaCompactSpace (Multiplicative ℝ) :=
    ofAddHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have hpos_Icc : ∀ L : ℝ, 0 < L → Multiplicative.ofAdd '' Icc (0 : ℝ) L ∈ posCompactSets m :=
    fun L hL ↦ ⟨isCompact_Icc.image ofAddHomeomorph.continuous, by
      rw [hm_apply, Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_pos.mpr hL⟩
  have hStrong : IsStrongFolnerNet m Aseq := by
    rw [isStrongFolnerNet_iff]
    refine ⟨fun n ↦ hpos_Icc ((n : ℝ) + 1) (by positivity), fun K hK ↦ ?_⟩
    obtain ⟨M, hM⟩ :=
      ((hK.1.inv.image ofAddHomeomorph.symm.continuous).image continuous_abs).bddAbove
    let R : ℝ := max M 1
    have hR1 : (1 : ℝ) ≤ R := le_max_right M 1
    have hR_pos : (0 : ℝ) < R := zero_lt_one.trans_le hR1
    have hKinv : ∀ u ∈ K⁻¹, |Multiplicative.toAdd u| ≤ R := fun u hu ↦
      (hM ⟨Multiplicative.toAdd u, ⟨u, hu, rfl⟩, rfl⟩).trans (le_max_left M 1)
    have hlim : IsNetLimit (fun n : ℕ ↦ ENNReal.ofReal (4 * R / ((n : ℝ) + 1))) 0 := by
      rw [isNetLimit_iff_tendsto]
      have ht : Tendsto (fun n : ℕ ↦ (4 * R) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((4 * R) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [div_eq_mul_inv, mul_zero] using ENNReal.tendsto_ofReal ht
    rw [isNetLimit_iff_tendsto] at hlim ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨⌈2 * R⌉₊, fun n hn ↦ ?_⟩)
    let L : ℝ := (n : ℝ) + 1
    have h2RL : 2 * R ≤ L :=
      (Nat.le_ceil (2 * R)).trans ((Nat.cast_le.mpr hn).trans (by linarith))
    have hbd : strongFolnerBoundary K (Aseq n) ⊆
        Multiplicative.ofAdd '' (Icc (-R) R ∪ Icc (L - R) (L + R)) := by
      rw [strongFolnerBoundary_def]
      rintro w ⟨⟨u, hu, a, ⟨r, ⟨hr0, hrL⟩, rfl⟩, rfl⟩, v, hv, b, hbAc, heq⟩
      obtain ⟨hu0, hu1⟩ := abs_le.mp (hKinv u hu)
      obtain ⟨hv0, hv1⟩ := abs_le.mp (hKinv v hv)
      refine ⟨Multiplicative.toAdd u + r, ?_, by simp⟩
      by_contra hnot
      simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hnot
      have hL_eq : (n : ℝ) + 1 = L := rfl
      rw [hL_eq] at hrL
      have hw1 : R < Multiplicative.toAdd u + r := hnot.1.resolve_left (by linarith)
      have hw2 : Multiplicative.toAdd u + r < L - R := hnot.2.resolve_right (by linarith)
      have heq_add : Multiplicative.toAdd v + Multiplicative.toAdd b =
          Multiplicative.toAdd u + r := by
        simpa using congrArg Multiplicative.toAdd heq
      have hb_mem : b ∈ Aseq n :=
        ⟨Multiplicative.toAdd b, ⟨by linarith, by linarith⟩, ofAdd_toAdd b⟩
      exact hbAc hb_mem
    have hmU : m (Multiplicative.ofAdd '' (Icc (-R) R ∪ Icc (L - R) (L + R))) ≤
        ENNReal.ofReal (4 * R) := by
      rw [hm_apply]
      calc volume (Icc (-R) R ∪ Icc (L - R) (L + R))
          ≤ volume (Icc (-R) R) + volume (Icc (L - R) (L + R)) := measure_union_le _ _
        _ = ENNReal.ofReal (4 * R) := by
            rw [Real.volume_Icc, Real.volume_Icc,
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
    have hmAn : m (Aseq n) = ENNReal.ofReal L := by
      rw [hm_apply, Real.volume_Icc, sub_zero]
    calc m (strongFolnerBoundary K (Aseq n)) / m (Aseq n)
        ≤ ENNReal.ofReal (4 * R) / ENNReal.ofReal L :=
          ENNReal.div_le_div ((measure_mono hbd).trans hmU) hmAn.ge
      _ = ENNReal.ofReal (4 * R / L) := (ENNReal.ofReal_div_of_pos (by linarith)).symm
  have hMono : ∀ n : ℕ, IsRightMonotile (Aseq n) := fun n ↦ by
    let L : ℝ := (n : ℝ) + 1
    have hL : 0 < L := by positivity
    let T : Set (Multiplicative ℝ) :=
      Multiplicative.ofAdd '' Set.range (fun k : ℤ ↦ L * (k : ℝ))
    refine ⟨isCompact_Icc.image ofAddHomeomorph.continuous, T,
      (Set.countable_range _).image _, ?_, fun s hs t ht hne ↦ ?_⟩
    · ext x; simp only [Set.mem_mul, mem_univ, iff_true]
      let k : ℤ := ⌊Multiplicative.toAdd x / L⌋
      let r : ℝ := Multiplicative.toAdd x - L * (k : ℝ)
      have hr0 : 0 ≤ r := by
        have := (le_div_iff₀ hL).mp (Int.floor_le (Multiplicative.toAdd x / L))
        linarith
      have hrL : r ≤ L := by
        have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (Multiplicative.toAdd x / L))
        linarith
      exact ⟨Multiplicative.ofAdd r, ⟨r, ⟨hr0, hrL⟩, rfl⟩,
        Multiplicative.ofAdd (L * (k : ℝ)), ⟨L * (k : ℝ), ⟨k, rfl⟩, rfl⟩,
        by rw [← ofAdd_add, show r + L * (k : ℝ) = Multiplicative.toAdd x by ring, ofAdd_toAdd]⟩
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [interior_ofAdd_image_Icc, ofAdd_image_mul_singleton] at hx₁ hx₂
      rcases hs with ⟨_, ⟨k₁, rfl⟩, rfl⟩; rcases ht with ⟨_, ⟨k₂, rfl⟩, rfl⟩
      rcases hx₁ with ⟨_, ⟨r₁, ⟨hr₁0, hr₁L⟩, rfl⟩, rfl⟩
      rcases hx₂ with ⟨_, ⟨r₂, ⟨hr₂0, hr₂L⟩, rfl⟩, heq⟩
      have heq' : r₂ + L * (k₂ : ℝ) = r₁ + L * (k₁ : ℝ) := by
        simpa using congrArg Multiplicative.toAdd heq
      have hk : k₁ = k₂ := by
        have h1 : (-1 : ℝ) < (k₁ : ℝ) - (k₂ : ℝ) := by nlinarith
        have h2 : (k₁ : ℝ) - (k₂ : ℝ) < 1 := by nlinarith
        have h1Z : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast h1
        have h2Z : k₁ - k₂ < 1 := by exact_mod_cast h2
        omega
      exact hne (by rw [hk])
  have hNest : IsTopologicallyNestedMonotileSeq m Aseq :=
    isTopologicallyNestedMonotileSeq_iff_mul_subset_interior.mpr
      ⟨⟨hStrong.isFolnerNet, hMono⟩, fun n ↦ ⟨Multiplicative.ofAdd (1 / 2), by
        rw [interior_ofAdd_image_Icc, ofAdd_image_mul_singleton]
        rintro _ ⟨_, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩
        exact ⟨r + 1 / 2, ⟨by linarith, by push_cast; linarith⟩, rfl⟩⟩⟩
  have : m.IsHaarMeasure := hhaar
  have : m.IsMulRightInvariant := hright
  have hamen : Amenable (Multiplicative ℝ) := hStrong.isFolnerNet.amenable
  have hdelone : IsDeloneMeasure m := isDeloneMeasure_haar m
  refine ⟨hsig, hamen, hhaar, hright, hdelone, hStrong, hNest, fun n ↦
    ⟨hpos_Icc ((n : ℝ) + 2) (by positivity), ?_⟩⟩
  rintro ⟨I, hIdisj, hcov⟩
  let U : Multiplicative ℝ → Set ℝ := fun s ↦
    Ioo (Multiplicative.toAdd s) ((n : ℝ) + 1 + Multiplicative.toAdd s)
  have hcovR : Icc (0 : ℝ) ((n : ℝ) + 2) ⊆ ⋃ s ∈ I, U s := by
    intro r hr
    have hmem := hcov ⟨r, hr, rfl⟩
    rw [mem_iUnion₂] at hmem ⊢
    obtain ⟨s, hsI, hxs⟩ := hmem
    rw [interior_ofAdd_image_Icc, ofAdd_image_mul_singleton] at hxs
    rcases hxs with ⟨_, ⟨q, ⟨hq0, hq1⟩, rfl⟩, heq⟩
    have hreq : q + Multiplicative.toAdd s = r := by
      simpa using congrArg Multiplicative.toAdd heq
    exact ⟨s, hsI, ⟨by linarith, by linarith⟩⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) ((n : ℝ) + 2) := ⟨le_rfl, by positivity⟩
  obtain ⟨s₀, hs₀I, h0s₀⟩ := mem_iUnion₂.mp (hcovR h0_mem)
  let W : Set ℝ := ⋃ s ∈ I.erase s₀, U s
  have hVW_disj : Disjoint (U s₀) W := by
    rw [Set.disjoint_iUnion₂_right]
    intro s hs
    have hne : s₀ ≠ s := (Finset.ne_of_mem_erase hs).symm
    have hd := hIdisj hs₀I (Finset.mem_of_mem_erase hs) hne
    dsimp only at hd
    rw [Set.disjoint_left] at hd ⊢
    intro r hr₀ hrs
    refine hd (a := Multiplicative.ofAdd r) ?_ ?_
    · rw [interior_ofAdd_image_Icc, ofAdd_image_mul_singleton]
      exact ⟨r, ⟨r - Multiplicative.toAdd s₀, ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩,
        by ring⟩, rfl⟩
    · rw [interior_ofAdd_image_Icc, ofAdd_image_mul_singleton]
      exact ⟨r, ⟨r - Multiplicative.toAdd s, ⟨by linarith [hrs.1], by linarith [hrs.2]⟩,
        by ring⟩, rfl⟩
  have hsub_union : Icc (0 : ℝ) ((n : ℝ) + 2) ⊆ U s₀ ∪ W := fun r hr ↦ by
    obtain ⟨s, hsI, hrs⟩ := mem_iUnion₂.mp (hcovR hr)
    by_cases hss₀ : s = s₀
    · exact Or.inl (hss₀ ▸ hrs)
    · exact Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨hss₀, hsI⟩) hrs)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hsub_U : Icc (0 : ℝ) ((n : ℝ) + 2) ⊆ U s₀ := by
    intro r hr
    rcases hsub_union hr with hrU | hrW
    · exact hrU
    · obtain ⟨z, -, hzUW⟩ := isPreconnected_Icc (a := (0 : ℝ)) (b := (n : ℝ) + 2)
        (U s₀) W isOpen_Ioo hW_open hsub_union ⟨0, h0_mem, h0s₀⟩ ⟨r, hr, hrW⟩
      exact (Set.disjoint_left.mp hVW_disj hzUW.1 hzUW.2).elim
  have hn2_mem : (n : ℝ) + 2 ∈ U s₀ := hsub_U ⟨by positivity, le_rfl⟩
  linarith [h0s₀.1, hn2_mem.2]

end DisjointInteriorCoverCounterexample

end Papers.arxiv_2107_04760
