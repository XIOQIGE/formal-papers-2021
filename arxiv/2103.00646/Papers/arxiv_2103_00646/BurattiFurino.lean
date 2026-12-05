module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Dieter Jungnickel,
   "Partitioned difference families: the storm has not yet passed", arXiv:2103.00646,
   https://arxiv.org/abs/2103.00646. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00646.Defs

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Buratti's Semiregular Automorphism Theorem and Furino's Construction

This module formalizes Section 1 (Theorem 1.1 `` and Corollary 1.2 ``)
of Buratti and Jungnickel (2021), *Partitioned difference families: the storm has not yet passed*:

1. **Semiregular automorphism actions and orbits**: `IsSemiregularOnNonzero`, `autOrbitFinset`,
   `nonzeroAutOrbits`, orbit disjointness, and orbit cardinality.
2. **Theorem 1.1 (``)**:
   - `buratti_disjointDifferenceFamily`: for any finite (possibly non-abelian) additive group `G`
     of order `v` and automorphism subgroup `A` of order `k` acting semiregularly on `G \ {0}`,
     the `A`-orbits on `G \ {0}` form a `(v, k, k - 1)`-DDF in `G`.
   - `buratti_disjointDifferenceFamily_split`: when `G` is abelian and `v * k` is odd, the orbit
     family partitions into two `(v, k, (k - 1) / 2)`-DDFs.
3. **Corollary 1.2 (``)**:
   - `exists_semiregular_subgroup_of_unit`: cyclic unit subgroups satisfying difference-unit
     regularity induce semiregular automorphism subgroups.
   - `furino_zmod_ddf` & `furino_zmod_ddf_half`: `(v, k, k - 1)`-DDFs (and
     `(v, k, (k - 1) / 2)`-DDFs for `Odd (v * k)`) in `ZMod v` when every prime divisor of `v` is
     `≡ 1 [MOD k]`.
   - `furino_piFiniteField_ddf` & `furino_piFiniteField_ddf_half`: general product of finite fields.
   - `furino_ringOfPrimePowers_ddf` & `furino_ringOfPrimePowers_ddf_half`: `(v, k, k - 1)`-DDFs
     (and `(v, k, (k - 1) / 2)`-DDFs for `Odd (v * k)`) in `RingOfPrimePowers v` (`R_v`).

Source: `main.tex` (`arXiv:2103.00646`), lines 74–88.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2103_00646

open Finset

section SemiregularActions

/-- An automorphism subgroup `A` of an additive group `G` acts *semiregularly on `G \ {0}`* if
for every `α ∈ A` and `g ≠ 0`, `α g = g` iff `α = 1`. -/
def IsSemiregularOnNonzero {G : Type*} [AddGroup G]
    (A : Subgroup (Multiplicative (G ≃+ G))) : Prop :=
  ∀ α ∈ A, ∀ g : G, g ≠ 0 → (α.toAdd g = g ↔ α = 1)

/-- Definitional unfolding of `IsSemiregularOnNonzero`. -/
lemma isSemiregularOnNonzero_def {G : Type*} [AddGroup G]
    (A : Subgroup (Multiplicative (G ≃+ G))) :
    IsSemiregularOnNonzero A =
      (∀ α ∈ A, ∀ g : G, g ≠ 0 → (α.toAdd g = g ↔ α = 1)) := by rfl

/-- Characterization of `IsSemiregularOnNonzero`. -/
@[simp, grind =] lemma isSemiregularOnNonzero_iff {G : Type*} [AddGroup G]
    {A : Subgroup (Multiplicative (G ≃+ G))} :
    IsSemiregularOnNonzero A ↔ ∀ α ∈ A, ∀ g : G, g ≠ 0 → (α.toAdd g = g ↔ α = 1) := by
  exact Iff.rfl

/-- The `A`-orbit of `g : G` as a finite subset of `G`. -/
noncomputable def autOrbitFinset {G : Type*} [AddGroup G] [Fintype G]
    (A : Subgroup (Multiplicative (G ≃+ G))) (g : G) : Finset G :=
  let _ := Classical.decPred fun x : G ↦ ∃ α ∈ A, α.toAdd g = x
  Finset.univ.filter fun x : G ↦ ∃ α ∈ A, α.toAdd g = x

/-- Definitional unfolding of `autOrbitFinset`. -/
lemma autOrbitFinset_def {G : Type*} [AddGroup G] [Fintype G]
    (A : Subgroup (Multiplicative (G ≃+ G))) (g : G) :
    autOrbitFinset A g =
      (let _ := Classical.decPred fun x : G ↦ ∃ α ∈ A, α.toAdd g = x
      Finset.univ.filter fun x : G ↦ ∃ α ∈ A, α.toAdd g = x) := by rfl

/-- Membership characterization for `autOrbitFinset`. -/
@[simp, grind =] lemma mem_autOrbitFinset {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {g x : G} :
    x ∈ autOrbitFinset A g ↔ ∃ α ∈ A, α.toAdd g = x := by
  classical
  simp [autOrbitFinset_def]

/-- Every element belongs to its own `A`-orbit. -/
lemma mem_autOrbitFinset_self {G : Type*} [AddGroup G] [Fintype G]
    (A : Subgroup (Multiplicative (G ≃+ G))) (g : G) : g ∈ autOrbitFinset A g :=
  mem_autOrbitFinset.mpr ⟨1, A.one_mem, rfl⟩

/-- Elements in the same `A`-orbit generate the same orbit finset. -/
lemma autOrbitFinset_eq_of_mem {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {g x : G} (hx : x ∈ autOrbitFinset A g) :
    autOrbitFinset A x = autOrbitFinset A g := by
  obtain ⟨α, hα, rfl⟩ := mem_autOrbitFinset.mp hx
  ext y
  simp only [mem_autOrbitFinset]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β * α, A.mul_mem hβ hα, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β * α⁻¹, A.mul_mem hβ (A.inv_mem hα), ?_⟩
    change ((β * α⁻¹) * α).toAdd g = β.toAdd g
    rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Distinct `A`-orbits are disjoint. -/
lemma autOrbitFinset_disjoint_of_ne {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {g₁ g₂ : G}
    (hne : autOrbitFinset A g₁ ≠ autOrbitFinset A g₂) :
    Disjoint (autOrbitFinset A g₁) (autOrbitFinset A g₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((autOrbitFinset_eq_of_mem hx₁).symm.trans (autOrbitFinset_eq_of_mem hx₂))

/-- The orbit of a nonzero element does not contain `0`. -/
lemma zero_notMem_autOrbitFinset {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {g : G} (hg : g ≠ 0) :
    (0 : G) ∉ autOrbitFinset A g := by
  rw [mem_autOrbitFinset]
  rintro ⟨α, _, hα⟩
  exact hg (by simpa using congrArg α.toAdd.symm hα)

/-- If `A` acts semiregularly on `G \ {0}` and `g ≠ 0`, then `|A · g| = |A|`. -/
theorem card_autOrbitFinset {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} (hsemi : IsSemiregularOnNonzero A)
    {g : G} (hg : g ≠ 0) : #(autOrbitFinset A g) = Nat.card A := by
  have hfin : Finite A := inferInstance
  let _ : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := A)]
  refine (Finset.card_bij (fun α _ ↦ α.1.toAdd g) ?_ ?_ ?_).symm
  · intro α _
    exact mem_autOrbitFinset.mpr ⟨α.1, α.2, rfl⟩
  · intro α _ β _ hab
    have hfix : (β.1⁻¹ * α.1).toAdd g = g := by
      change β.1.toAdd.symm (α.1.toAdd g) = g
      rw [hab, AddEquiv.symm_apply_apply]
    have h1 : β.1⁻¹ * α.1 = 1 :=
      (hsemi _ (A.mul_mem (A.inv_mem β.2) α.2) g hg).mp hfix
    exact Subtype.ext (eq_of_inv_mul_eq_one h1).symm
  · intro x hx
    obtain ⟨α, hα, rfl⟩ := mem_autOrbitFinset.mp hx
    exact ⟨⟨α, hα⟩, Finset.mem_univ _, rfl⟩

/-- The finite family of `A`-orbits on `G \ {0}`. -/
noncomputable def nonzeroAutOrbits {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Subgroup (Multiplicative (G ≃+ G))) : Finset (Finset G) :=
  (Finset.univ.erase (0 : G)).image (autOrbitFinset A)

/-- Definitional unfolding of `nonzeroAutOrbits`. -/
lemma nonzeroAutOrbits_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Subgroup (Multiplicative (G ≃+ G))) :
    nonzeroAutOrbits A = (Finset.univ.erase (0 : G)).image (autOrbitFinset A) := by rfl

/-- Membership characterization for `nonzeroAutOrbits`. -/
@[simp, grind =] lemma mem_nonzeroAutOrbits {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {B : Finset G} :
    B ∈ nonzeroAutOrbits A ↔ ∃ g : G, g ≠ 0 ∧ autOrbitFinset A g = B := by
  simp [nonzeroAutOrbits_def]

/-- The `A`-orbit of any nonzero element belongs to `nonzeroAutOrbits A`. -/
lemma autOrbitFinset_mem_nonzeroAutOrbits {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Subgroup (Multiplicative (G ≃+ G))) {g : G} (hg : g ≠ 0) :
    autOrbitFinset A g ∈ nonzeroAutOrbits A :=
  mem_nonzeroAutOrbits.mpr ⟨g, hg, rfl⟩

/-- The blocks of `nonzeroAutOrbits A` are pairwise disjoint. -/
lemma nonzeroAutOrbits_pairwise_disjoint {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Subgroup (Multiplicative (G ≃+ G))) :
    Pairwise (fun B₁ B₂ : nonzeroAutOrbits A ↦ Disjoint B₁.1 B₂.1) := by
  intro B₁ B₂ hne
  obtain ⟨g₁, _, hg₁⟩ := mem_nonzeroAutOrbits.mp B₁.2
  obtain ⟨g₂, _, hg₂⟩ := mem_nonzeroAutOrbits.mp B₂.2
  rw [← hg₁, ← hg₂]
  exact autOrbitFinset_disjoint_of_ne (fun heq ↦ hne (Subtype.ext (hg₁.symm.trans (heq.trans hg₂))))

end SemiregularActions

section BurattiTheorem

private lemma bijective_aut_sub_id {G : Type*} [AddGroup G] [Finite G]
    {A : Subgroup (Multiplicative (G ≃+ G))} (hsemi : IsSemiregularOnNonzero A)
    {α : Multiplicative (G ≃+ G)} (hα : α ∈ A) (hne : α ≠ 1) :
    Function.Bijective (fun x : G ↦ α.toAdd x - x) := by
  refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
  have hfix : α.toAdd (-y + x) = -y + x := by
    have h1 : -α.toAdd y + (α.toAdd x - x) + x = -α.toAdd y + (α.toAdd y - y) + x := by
      rw [hxy]
    have hlhs : -α.toAdd y + (α.toAdd x - x) + x = α.toAdd (-y + x) := by
      rw [sub_eq_add_neg, add_assoc, add_assoc, neg_add_cancel, add_zero, map_add, map_neg]
    have hrhs : -α.toAdd y + (α.toAdd y - y) + x = -y + x := by
      rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
    rw [hlhs, hrhs] at h1
    exact h1
  have hzero : -y + x = 0 := by
    by_contra hne0
    exact hne ((hsemi α hα (-y + x) hne0).mp hfix)
  exact (neg_add_eq_zero.mp hzero).symm

private noncomputable def orbitQuotient {G : Type*} [AddGroup G] [Fintype G]
    (A : Subgroup (Multiplicative (G ≃+ G))) (x y : G) : A :=
  let _ := Classical.propDecidable (x ∈ autOrbitFinset A y)
  if h : x ∈ autOrbitFinset A y then
    ⟨(mem_autOrbitFinset.mp h).choose, (mem_autOrbitFinset.mp h).choose_spec.1⟩
  else 1

private lemma orbitQuotient_spec {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {x y : G} (h : x ∈ autOrbitFinset A y) :
    (orbitQuotient A x y).1.toAdd y = x := by
  classical
  dsimp only [orbitQuotient]
  split_ifs
  exact (mem_autOrbitFinset.mp h).choose_spec.2

private lemma orbitQuotient_eq_of_apply {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} (hsemi : IsSemiregularOnNonzero A)
    {y : G} (hy : y ≠ 0) (α : A) :
    orbitQuotient A (α.1.toAdd y) y = α := by
  have hmem : α.1.toAdd y ∈ autOrbitFinset A y := mem_autOrbitFinset.mpr ⟨α.1, α.2, rfl⟩
  have heq : (orbitQuotient A (α.1.toAdd y) y).1.toAdd y = α.1.toAdd y :=
    orbitQuotient_spec hmem
  have hfix : (α.1⁻¹ * (orbitQuotient A (α.1.toAdd y) y).1).toAdd y = y := by
    change α.1.toAdd.symm ((orbitQuotient A (α.1.toAdd y) y).1.toAdd y) = y
    rw [heq, AddEquiv.symm_apply_apply]
  have h1 := (hsemi _ (A.mul_mem (A.inv_mem α.2) (orbitQuotient A _ y).2) y hy).mp hfix
  exact Subtype.ext (eq_of_inv_mul_eq_one h1).symm

/-- **Theorem 1.1 (``, Part 1)**: if an automorphism group `A` of order `k` of a
finite (possibly non-abelian) additive group `G` of order `v` acts semiregularly on `G \ {0}`,
then the set of `A`-orbits on `G \ {0}` is a `(v, k, k - 1)`-disjoint difference family in `G`. -/
theorem buratti_disjointDifferenceFamily {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k : ℕ} (A : Subgroup (Multiplicative (G ≃+ G)))
    (hv : Fintype.card G = v) (hk : Nat.card A = k) (hsemi : IsSemiregularOnNonzero A) :
    IsDisjointDifferenceFamily v k (k - 1) (fun B : nonzeroAutOrbits A ↦ B.1) := by
  classical
  refine isDisjointDifferenceFamily_iff.mpr
    ⟨Finset.isDifferenceFamily_iff.mpr ⟨hv, fun B ↦ ?_, fun d hd ↦ ?_⟩,
      nonzeroAutOrbits_pairwise_disjoint A⟩
  · obtain ⟨g, hg, hgB⟩ := mem_nonzeroAutOrbits.mp B.2
    rw [← hgB, card_autOrbitFinset hsemi hg, hk]
  · let _ : Fintype A := Fintype.ofFinite A
    let S : Finset (Σ B : nonzeroAutOrbits A, G × G) :=
      (Finset.univ : Finset (nonzeroAutOrbits A)).sigma
        fun B ↦ (B.1 ×ˢ B.1).filter fun p : G × G ↦ p.1 - p.2 = d
    have hsum : (∑ B : nonzeroAutOrbits A, Finset.addDiffCount B.1 B.1 d) = #S := by
      simp only [S, Finset.card_sigma]
      exact Finset.sum_congr rfl fun B _ ↦ Finset.addDiffCount_eq_card_filter_sub B.1 B.1 d
    let fwd : ∀ s ∈ S, A := fun s _ ↦ orbitQuotient A s.2.1 s.2.2
    let bwd : ∀ α ∈ (Finset.univ : Finset A).erase 1, Σ B : nonzeroAutOrbits A, G × G :=
      fun α hα ↦
        have hne : α.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hα).1 (Subtype.ext h)
        let hbij := bijective_aut_sub_id hsemi α.2 hne
        let y := (hbij.surjective d).choose
        have hy : y ≠ 0 := by
          intro hy0
          have hy_eq : α.1.toAdd y - y = d := (hbij.surjective d).choose_spec
          rw [hy0, map_zero, sub_zero] at hy_eq
          exact hd hy_eq.symm
        ⟨⟨autOrbitFinset A y, autOrbitFinset_mem_nonzeroAutOrbits A hy⟩, (α.1.toAdd y, y)⟩
    have hbij : #S = #((Finset.univ : Finset A).erase 1) := by
      refine Finset.card_bij' fwd bwd ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨B, ⟨x, y⟩⟩ := s
        have hs' := Finset.mem_sigma.mp hs
        have hf := Finset.mem_filter.mp hs'.2
        have hp := Finset.mem_product.mp hf.1
        obtain ⟨g₀, _, hg₀⟩ := mem_nonzeroAutOrbits.mp B.2
        have hBeq : B.1 = autOrbitFinset A y := by
          rw [← hg₀]
          exact (autOrbitFinset_eq_of_mem (hg₀ ▸ hp.2)).symm
        have hxmem : x ∈ autOrbitFinset A y := hBeq ▸ hp.1
        have hsub : (orbitQuotient A x y).1.toAdd y - y = d := by
          rw [orbitQuotient_spec hxmem]; exact hf.2
        refine Finset.mem_erase.mpr ⟨fun h1 ↦ ?_, Finset.mem_univ _⟩
        dsimp only [fwd] at h1
        rw [h1] at hsub
        exact hd (by simpa using hsub.symm)
      · intro α hα
        dsimp only [bwd]
        have hne : α.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hα).1 (Subtype.ext h)
        let hbij := bijective_aut_sub_id hsemi α.2 hne
        let y := (hbij.surjective d).choose
        have hy_spec : α.1.toAdd y - y = d := (hbij.surjective d).choose_spec
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨mem_autOrbitFinset.mpr ⟨α.1, α.2, rfl⟩,
            mem_autOrbitFinset_self A y⟩, hy_spec⟩⟩
      · intro s hs
        obtain ⟨⟨B, hB⟩, ⟨x, y⟩⟩ := s
        have hs' := Finset.mem_sigma.mp hs
        have hf := Finset.mem_filter.mp hs'.2
        have hp := Finset.mem_product.mp hf.1
        obtain ⟨g₀, _, hg₀⟩ := mem_nonzeroAutOrbits.mp hB
        have hBeq : B = autOrbitFinset A y := by
          rw [← hg₀]
          exact (autOrbitFinset_eq_of_mem (hg₀ ▸ hp.2)).symm
        have hxmem : x ∈ autOrbitFinset A y := hBeq ▸ hp.1
        let α := fwd ⟨⟨B, hB⟩, (x, y)⟩ hs
        have hα1 : α ≠ 1 := by
          intro h1
          have hspec := orbitQuotient_spec hxmem
          change α.1.toAdd y = x at hspec
          rw [h1] at hspec
          exact hd (by simpa [← hspec] using hf.2.symm)
        have hα1' : α.1 ≠ 1 := fun h ↦ hα1 (Subtype.ext h)
        let hbij := bijective_aut_sub_id hsemi α.2 hα1'
        let y' := (hbij.surjective d).choose
        have hy'_spec : α.1.toAdd y' - y' = d := (hbij.surjective d).choose_spec
        have hy_spec : α.1.toAdd y - y = d := by
          change (orbitQuotient A x y).1.toAdd y - y = d
          rw [orbitQuotient_spec hxmem]; exact hf.2
        have hy_eq : y' = y := hbij.1 (hy'_spec.trans hy_spec.symm)
        have hx_eq : α.1.toAdd y' = x := by
          rw [hy_eq]; exact orbitQuotient_spec hxmem
        have hB_eq : autOrbitFinset A y' = B := by rw [hy_eq, ← hBeq]
        dsimp only [bwd]
        exact Sigma.ext (Subtype.ext hB_eq) (by
          apply heq_of_eq; exact Prod.ext hx_eq hy_eq)
      · intro α hα
        dsimp only [fwd, bwd]
        have hne : α.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hα).1 (Subtype.ext h)
        let hbij := bijective_aut_sub_id hsemi α.2 hne
        let y := (hbij.surjective d).choose
        have hy : y ≠ 0 := by
          intro hy0
          have hy_eq : α.1.toAdd y - y = d := (hbij.surjective d).choose_spec
          rw [hy0, map_zero, sub_zero] at hy_eq
          exact hd hy_eq.symm
        exact orbitQuotient_eq_of_apply hsemi hy α
    rw [hsum, hbij, Finset.card_erase_of_mem (Finset.mem_univ (1 : A)), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hk]

private lemma neg_orbit_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Subgroup (Multiplicative (G ≃+ G))) (g : G) :
    (autOrbitFinset A g).map (AddEquiv.neg G).toEmbedding = autOrbitFinset A (-g) := by
  ext x
  simp only [Finset.mem_map, mem_autOrbitFinset]
  constructor
  · rintro ⟨y, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    change α.toAdd (-g) = -(α.toAdd g)
    exact map_neg α.toAdd g
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α.toAdd g, ⟨α, hα, rfl⟩, ?_⟩
    change -(α.toAdd g) = α.toAdd (-g)
    exact (map_neg α.toAdd g).symm

private lemma neg_orbit_ne_self {G : Type*} [AddCommGroup G] [Fintype G]
    {v k : ℕ} {A : Subgroup (Multiplicative (G ≃+ G))}
    (hv : Fintype.card G = v) (hk : Nat.card A = k) (hvk : Odd (v * k))
    (hsemi : IsSemiregularOnNonzero A) {g : G} (hg : g ≠ 0) :
    (autOrbitFinset A g).map (AddEquiv.neg G).toEmbedding ≠ autOrbitFinset A g := by
  have hv_odd : Odd v := (Nat.odd_mul.mp hvk).1
  have hk_odd : Odd k := (Nat.odd_mul.mp hvk).2
  intro heq
  rw [neg_orbit_eq] at heq
  have hmem : -g ∈ autOrbitFinset A g := heq ▸ mem_autOrbitFinset_self A (-g)
  obtain ⟨α, hα, hαg⟩ := mem_autOrbitFinset.mp hmem
  have hfix : (α ^ 2).toAdd g = g := by
    change α.toAdd (α.toAdd g) = g
    rw [hαg, map_neg, hαg, neg_neg]
  have hsq : α ^ 2 = 1 := (hsemi _ (A.pow_mem hα 2) g hg).mp hfix
  have hsq_sub : (⟨α, hα⟩ : A) ^ 2 = 1 := Subtype.ext hsq
  have hord_dvd_two : orderOf (⟨α, hα⟩ : A) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq_sub
  let _ : Fintype A := Fintype.ofFinite A
  have hord_dvd_k : orderOf (⟨α, hα⟩ : A) ∣ k := by
    rw [← hk, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hord_odd : Odd (orderOf (⟨α, hα⟩ : A)) := hk_odd.of_dvd_nat hord_dvd_k
  have hord_one : orderOf (⟨α, hα⟩ : A) = 1 := by
    have hle : orderOf (⟨α, hα⟩ : A) ≤ 2 := Nat.le_of_dvd (by decide) hord_dvd_two
    have hpos : 0 < orderOf (⟨α, hα⟩ : A) := orderOf_pos _
    rcases hord_odd with ⟨t, ht⟩
    omega
  have hα1 : α = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp hord_one)
  rw [hα1] at hαg
  have h2g : 2 • g = 0 := by
    calc
      2 • g = g + g := two_nsmul g
      _ = g + -g := by rw [← (show g = -g from hαg)]
      _ = 0 := add_neg_cancel g
  have hadd_dvd : addOrderOf g ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2g
  have hadd_dvd_v : addOrderOf g ∣ v := hv ▸ addOrderOf_dvd_card
  have hadd_odd : Odd (addOrderOf g) := hv_odd.of_dvd_nat hadd_dvd_v
  have hadd_one : addOrderOf g = 1 := by
    have hle : addOrderOf g ≤ 2 := Nat.le_of_dvd (by decide) hadd_dvd
    have hpos : 0 < addOrderOf g := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
    rcases hadd_odd with ⟨t, ht⟩
    omega
  exact hg (AddMonoid.addOrderOf_eq_one_iff.mp hadd_one)

/-- **Theorem 1.1 (``, Part 2)**: when `G` is abelian and `v * k` is odd, the set
`nonzeroAutOrbits A` of `A`-orbits on `G \ {0}` splits into two disjoint `(v, k, (k - 1) / 2)`-DDFs
in `G`. -/
theorem buratti_disjointDifferenceFamily_split {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k : ℕ} (A : Subgroup (Multiplicative (G ≃+ G)))
    (hv : Fintype.card G = v) (hk : Nat.card A = k) (hvk : Odd (v * k))
    (hsemi : IsSemiregularOnNonzero A) :
    ∃ F₁ F₂ : Finset (Finset G),
      F₁ ∪ F₂ = nonzeroAutOrbits A ∧ Disjoint F₁ F₂ ∧
        IsDisjointDifferenceFamily v k ((k - 1) / 2) (fun B : F₁ ↦ B.1) ∧
        IsDisjointDifferenceFamily v k ((k - 1) / 2) (fun B : F₂ ↦ B.1) := by
  classical
  have hfull := buratti_disjointDifferenceFamily A hv hk hsemi
  let τ : Finset G → Finset G := fun B ↦ B.map (AddEquiv.neg G).toEmbedding
  have hτ_invol : ∀ B : Finset G, τ (τ B) = B := by
    intro B
    ext x
    simp only [τ, Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, hy⟩, hx⟩
      have hy' : -z = y := hy
      have hx' : -y = x := hx
      simpa [← hy', ← hx'] using hz
    · intro hx
      exact ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩
  have hτ_mem : ∀ B ∈ nonzeroAutOrbits A, τ B ∈ nonzeroAutOrbits A := by
    intro B hB
    obtain ⟨g, hg, rfl⟩ := mem_nonzeroAutOrbits.mp hB
    exact mem_nonzeroAutOrbits.mpr ⟨-g, neg_ne_zero.mpr hg, (neg_orbit_eq A g).symm⟩
  have hτ_ne : ∀ B ∈ nonzeroAutOrbits A, τ B ≠ B := by
    intro B hB
    obtain ⟨g, hg, rfl⟩ := mem_nonzeroAutOrbits.mp hB
    exact neg_orbit_ne_self hv hk hvk hsemi hg
  let e : nonzeroAutOrbits A ≃ Fin (Fintype.card (nonzeroAutOrbits A)) :=
    Fintype.equivFin (nonzeroAutOrbits A)
  let τ' : nonzeroAutOrbits A → nonzeroAutOrbits A := fun B ↦ ⟨τ B.1, hτ_mem B.1 B.2⟩
  let S₁ : Finset (nonzeroAutOrbits A) := Finset.univ.filter fun B ↦ e B < e (τ' B)
  let S₂ : Finset (nonzeroAutOrbits A) := Finset.univ.filter fun B ↦ e (τ' B) < e B
  let F₁ : Finset (Finset G) := S₁.image Subtype.val
  let F₂ : Finset (Finset G) := S₂.image Subtype.val
  have hτ'_ne : ∀ B : nonzeroAutOrbits A, τ' B ≠ B := fun B h ↦
    hτ_ne B.1 B.2 (congrArg Subtype.val h)
  have hτ'_invol : ∀ B : nonzeroAutOrbits A, τ' (τ' B) = B := fun B ↦
    Subtype.ext (hτ_invol B.1)
  have hS_union : S₁ ∪ S₂ = Finset.univ := by
    ext B
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (e.injective.ne (hτ'_ne B).symm).lt_or_gt⟩
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hS₂_eq : S₂ = S₁.image τ' := by
    ext B
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hB
      refine ⟨τ' B, ?_, hτ'_invol B⟩
      simpa only [hτ'_invol] using hB
    · rintro ⟨C, hC, rfl⟩
      simpa only [hτ'_invol] using hC
  have hF_union : F₁ ∪ F₂ = nonzeroAutOrbits A := by
    ext B
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨C, _, rfl⟩ | ⟨C, _, rfl⟩) <;> exact C.2
    · intro hB
      have huniv : (⟨B, hB⟩ : nonzeroAutOrbits A) ∈ S₁ ∪ S₂ := hS_union ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp huniv with h1 | h2
      · exact Or.inl ⟨⟨B, hB⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨B, hB⟩, h2, rfl⟩
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    rcases Finset.mem_image.mp h1 with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨C₂, hC₂, heq⟩
    have hCeq : C₁ = C₂ := Subtype.ext heq.symm
    subst hCeq
    exact Finset.disjoint_left.mp hS_disj hC₁ hC₂
  have hτ_diff : ∀ (B : Finset G) (d : G),
      Finset.addDiffCount (τ B) (τ B) d = Finset.addDiffCount B B d := by
    intro B d
    have hmap := Finset.addDiffCount_map_addEquiv (AddEquiv.neg G) B B (-d)
    have hneg_d : (AddEquiv.neg G) (-d) = d := neg_neg d
    rw [hneg_d, Finset.addDiffCount_neg] at hmap
    exact hmap
  have hF_sum_eq : ∀ d : G,
      (∑ B ∈ F₁, Finset.addDiffCount B B d) = ∑ B ∈ F₂, Finset.addDiffCount B B d := by
    intro d
    have hF₁ : (∑ B ∈ F₁, Finset.addDiffCount B B d) = ∑ C ∈ S₁, Finset.addDiffCount C.1 C.1 d :=
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
    have hF₂ : (∑ B ∈ F₂, Finset.addDiffCount B B d) = ∑ C ∈ S₂, Finset.addDiffCount C.1 C.1 d :=
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [hF₁, hF₂, hS₂_eq, Finset.sum_image]
    · exact (Finset.sum_congr rfl fun C _ ↦ hτ_diff C.1 d).symm
    · intro C₁ _ C₂ _ heq
      simpa only [hτ'_invol] using congrArg τ' heq
  have hF_sub : ∀ {F' : Finset (Finset G)}, F' ⊆ nonzeroAutOrbits A →
      (∀ d : G, d ≠ 0 → ∑ B ∈ F', Finset.addDiffCount B B d = (k - 1) / 2) →
      IsDisjointDifferenceFamily v k ((k - 1) / 2) (fun B : F' ↦ B.1) := by
    intro F' hsub hsum
    refine isDisjointDifferenceFamily_iff.mpr
      ⟨Finset.isDifferenceFamily_iff.mpr ⟨hv, fun B ↦ ?_, fun d hd ↦ ?_⟩, fun B₁ B₂ hne ↦ ?_⟩
    · exact hfull.card_block ⟨B.1, hsub B.2⟩
    · rw [Finset.sum_coe_sort F' (fun B ↦ Finset.addDiffCount B B d)]
      exact hsum d hd
    · have hne' : (⟨B₁.1, hsub B₁.2⟩ : nonzeroAutOrbits A) ≠ ⟨B₂.1, hsub B₂.2⟩ :=
        fun heq ↦ hne (Subtype.ext (congrArg (fun B : nonzeroAutOrbits A ↦ B.1) heq))
      exact hfull.pairwise_disjoint hne'
  refine ⟨F₁, F₂, hF_union, hF_disj, hF_sub (fun B hB ↦ ?_) fun d hd ↦ ?_,
    hF_sub (fun B hB ↦ ?_) fun d hd ↦ ?_⟩
  · rw [← hF_union]; exact Finset.mem_union_left F₂ hB
  · have htot : ∑ B ∈ nonzeroAutOrbits A, Finset.addDiffCount B B d = k - 1 := by
      have h := hfull.sum_addDiffCount_eq hd
      rwa [Finset.sum_coe_sort (nonzeroAutOrbits A) (fun B ↦ Finset.addDiffCount B B d)] at h
    rw [← hF_union, Finset.sum_union hF_disj, ← hF_sum_eq d, ← two_mul] at htot
    omega
  · rw [← hF_union]; exact Finset.mem_union_right F₁ hB
  · have htot : ∑ B ∈ nonzeroAutOrbits A, Finset.addDiffCount B B d = k - 1 := by
      have h := hfull.sum_addDiffCount_eq hd
      rwa [Finset.sum_coe_sort (nonzeroAutOrbits A) (fun B ↦ Finset.addDiffCount B B d)] at h
    rw [← hF_union, Finset.sum_union hF_disj, hF_sum_eq d, ← two_mul] at htot
    omega

end BurattiTheorem

section FurinoCorollary

private def unitMulAddAut {R : Type*} [Ring R] (u : Rˣ) : R ≃+ R where
  toFun x := (u : R) * x
  invFun x := (u⁻¹ : Rˣ) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _

private def unitToAddAutHom (R : Type*) [Ring R] : Rˣ →* Multiplicative (R ≃+ R) where
  toFun u := Multiplicative.ofAdd (unitMulAddAut u)
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext x
    simp [unitMulAddAut]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    ext x
    simp [unitMulAddAut, mul_assoc]

private lemma unitToAddAutHom_injective (R : Type*) [Ring R] :
    Function.Injective (unitToAddAutHom R) := by
  intro u v huv
  apply Units.ext
  have h1 := congrArg (fun α : Multiplicative (R ≃+ R) ↦ α.toAdd 1) huv
  simpa [unitToAddAutHom, unitMulAddAut] using h1

/-- A subgroup `A ≤ Rˣ` whose nontrivial elements satisfy `IsUnit (a - 1)` induces an additive
automorphism subgroup of the same cardinality acting semiregularly on `R \ {0}`. -/
theorem exists_semiregular_subgroup_of_unit {R : Type*} [Ring R]
    (A : Subgroup Rˣ) (hreg : ∀ a ∈ A, a ≠ 1 → IsUnit ((a : R) - 1)) :
    ∃ A' : Subgroup (Multiplicative (R ≃+ R)),
      Nat.card A' = Nat.card A ∧ IsSemiregularOnNonzero A' := by
  refine ⟨A.map (unitToAddAutHom R), ?_, ?_⟩
  · exact Nat.card_congr (A.equivMapOfInjective _ (unitToAddAutHom_injective R)).symm.toEquiv
  · rintro β ⟨a, ha, rfl⟩ g hg
    constructor
    · intro hfix
      have hzero : ((a : R) - 1) * g = 0 := by
        have h : (a : R) * g = g := hfix
        rw [sub_mul, one_mul, h, sub_self]
      by_contra hne
      have ha1 : a ≠ 1 := fun h1 ↦ hne (by rw [h1, map_one])
      obtain ⟨w, hw⟩ := hreg a ha ha1
      have hg0 : g = 0 := by
        calc
          g = 1 * g := (one_mul g).symm
          _ = ((w⁻¹ : Rˣ) : R) * ((w : Rˣ) : R) * g := by simp
          _ = ((w⁻¹ : Rˣ) : R) * (((a : R) - 1) * g) := by rw [hw, mul_assoc]
          _ = 0 := by rw [hzero, mul_zero]
      exact hg hg0
    · intro h1
      rw [h1]
      rfl

private lemma unit_sub_one_of_cyclic_primePow {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hkdvd : k ∣ p - 1) :
    ∃ u : (ZMod (p ^ e))ˣ, orderOf u = k ∧
      ∀ a ∈ Subgroup.zpowers u, a ≠ 1 → IsUnit ((a : ZMod (p ^ e)) - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let _ : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ e))ˣ)
  have hordg : orderOf g = p ^ (e - 1) * (p - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
  have hdvd_ord : k ∣ orderOf g := hordg ▸ dvd_mul_of_dvd_right hkdvd _
  let u : (ZMod (p ^ e))ˣ := g ^ (orderOf g / k)
  have hord_u : orderOf u = k := by
    have he' : p ^ (e - 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hpos : orderOf g ≠ 0 := by rw [hordg]; exact Nat.mul_ne_zero he' hp1.ne'
    exact orderOf_pow_orderOf_div hpos hdvd_ord
  refine ⟨u, hord_u, fun a ha hane ↦ ?_⟩
  let hdvd_pe : p ∣ p ^ e := dvd_pow_self p he.ne'
  let π : (ZMod (p ^ e))ˣ →* (ZMod p)ˣ := ZMod.unitsMap hdvd_pe
  have hπ_surj : Function.Surjective π := ZMod.unitsMap_surjective hdvd_pe
  have hker_card : Nat.card π.ker = p ^ (e - 1) := by
    have hidx : π.ker.index = Nat.card (ZMod p)ˣ := by
      have heq := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
      rw [Subgroup.index_eq_card, Nat.card_congr heq.toEquiv]
    have hmul := π.ker.card_mul_index
    rw [hidx, Nat.card_eq_fintype_card (α := (ZMod (p ^ e))ˣ), ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp he, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
      ZMod.card_units_eq_totient, Nat.totient_prime hp] at hmul
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have heq : Nat.card π.ker * (p - 1) = p ^ (e - 1) * (p - 1) := by
      simpa [mul_comm (p - 1)] using hmul
    exact Nat.eq_of_mul_eq_mul_right hp1_pos heq
  have hπ_ne : π a ≠ 1 := by
    intro h1
    have ha_ker : a ∈ π.ker := h1
    let _ : Fintype π.ker := Fintype.ofFinite π.ker
    have hdvd_ker : orderOf a ∣ p ^ (e - 1) := by
      rw [← hker_card, Nat.card_eq_fintype_card, ← Subgroup.orderOf_mk a ha_ker]
      exact orderOf_dvd_card
    have ha_pow : a ^ k = 1 := by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hord_u,
        pow_orderOf_eq_one, one_zpow]
    have hdvd_k : orderOf a ∣ k := orderOf_dvd_iff_pow_eq_one.mpr ha_pow
    have hcop_kp : Nat.Coprime k p := by
      have hcop : Nat.Coprime (p - 1) p :=
        (Nat.coprime_self_sub_left hp.pos).mpr (Nat.coprime_one_left p)
      exact hcop.coprime_dvd_left hkdvd
    have hcop : Nat.Coprime k (p ^ (e - 1)) := hcop_kp.pow_right (e - 1)
    have hord1 : orderOf a = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_k hdvd_ker)
    exact hane (orderOf_eq_one_iff.mp hord1)
  have hcast_ne : ZMod.castHom hdvd_pe (ZMod p) ((a : ZMod (p ^ e)) - 1) ≠ 0 := by
    rw [map_sub, map_one]
    intro h0
    have heq : (ZMod.castHom hdvd_pe (ZMod p)) (a : ZMod (p ^ e)) = 1 := sub_eq_zero.mp h0
    apply hπ_ne
    apply Units.ext
    simpa [π, ZMod.unitsMap_def] using heq
  have hndvd : ¬ p ∣ ((a : ZMod (p ^ e)) - 1).val := by
    intro hdvd
    apply hcast_ne
    rw [← ZMod.natCast_zmod_val ((a : ZMod (p ^ e)) - 1), ZMod.castHom_apply,
      ZMod.cast_natCast hdvd_pe, ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [← ZMod.natCast_zmod_val ((a : ZMod (p ^ e)) - 1), ZMod.isUnit_iff_coprime]
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e

private lemma pos_of_primeFactors_modEq {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ≡ 1 [MOD k]) : 0 < k := by
  by_contra hk0
  have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
  subst hkeq
  have hne : v.primeFactors.Nonempty :=
    ⟨v.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), v.minFac_dvd, by omega⟩⟩
  obtain ⟨p, hp⟩ := hne
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp1 := hmod p hp
  rw [Nat.modEq_zero_iff] at hp1
  exact hp_prime.ne_one hp1

private lemma exists_zmod_semiregular_subgroup {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ≡ 1 [MOD k]) :
    have : NeZero v := ⟨by omega⟩
    ∃ A : Subgroup (ZMod v)ˣ,
      Nat.card A = k ∧ ∀ a ∈ A, a ≠ 1 → IsUnit ((a : ZMod v) - 1) := by
  have hkpos : 0 < k := pos_of_primeFactors_modEq hv hmod
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨⊥, Nat.card_unique, fun a ha hne ↦ False.elim (hne (Subgroup.mem_bot.mp ha))⟩
  · have hk2 : 2 ≤ k := by omega
    have hv0 : v ≠ 0 := by omega
    have : NeZero v := ⟨hv0⟩
    have hmem_p : ∀ p : v.primeFactors,
        ∃ up : (ZMod (p.1 ^ (v.factorization p.1)))ˣ, orderOf up = k ∧
          ∀ a ∈ Subgroup.zpowers up, a ≠ 1 →
            IsUnit ((a : ZMod (p.1 ^ (v.factorization p.1))) - 1) := by
      intro p
      have hp := Nat.prime_of_mem_primeFactors p.2
      have he : 0 < v.factorization p.1 :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact p.2))
      have hk_dvd : k ∣ p.1 - 1 := (Nat.modEq_iff_dvd' hp.pos).mp (hmod p.1 p.2).symm
      have hp3 : 3 ≤ p.1 := by
        have hk_le : k ≤ p.1 - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hk_dvd
        omega
      exact unit_sub_one_of_cyclic_primePow hp (by omega) he hk_dvd
    let u_p : ∀ p : v.primeFactors, (ZMod (p.1 ^ (v.factorization p.1)))ˣ :=
      fun p ↦ (hmem_p p).choose
    have hu_ord : ∀ p, orderOf (u_p p) = k := fun p ↦ (hmem_p p).choose_spec.1
    have hu_reg : ∀ p, ∀ a ∈ Subgroup.zpowers (u_p p), a ≠ 1 →
        IsUnit ((a : ZMod (p.1 ^ (v.factorization p.1))) - 1) := fun p ↦ (hmem_p p).choose_spec.2
    let eR : ZMod v ≃+* ∀ p : v.primeFactors, ZMod (p.1 ^ (v.factorization p.1)) :=
      ZMod.equivPi v hv0
    let eU : (ZMod v)ˣ ≃* ∀ p : v.primeFactors, (ZMod (p.1 ^ (v.factorization p.1)))ˣ :=
      (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.piUnits
    let u : (ZMod v)ˣ := eU.symm u_p
    have hp_ne : Nonempty v.primeFactors :=
      ⟨⟨v.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), v.minFac_dvd, hv0⟩⟩⟩
    have hu_pow_k : u ^ k = 1 := by
      apply eU.injective
      rw [map_pow, map_one]
      ext1 p
      rw [Pi.pow_apply, Pi.one_apply]
      have hcoord : eU u p = u_p p := by simp [u]
      rw [hcoord, ← hu_ord p, pow_orderOf_eq_one]
    have hord_u : orderOf u = k := by
      rw [orderOf_eq_iff hkpos]
      refine ⟨hu_pow_k, fun m hm hmpos hpow ↦ ?_⟩
      obtain ⟨p₀⟩ := hp_ne
      have hp0 : u_p p₀ ^ m = 1 := by
        have h := congrArg (fun x ↦ eU x p₀) hpow
        simpa [u, map_pow] using h
      have hdvd : k ∣ m := hu_ord p₀ ▸ orderOf_dvd_iff_pow_eq_one.mpr hp0
      exact absurd (Nat.le_of_dvd hmpos hdvd) (not_le_of_gt hm)
    refine ⟨Subgroup.zpowers u, by rw [Nat.card_zpowers, hord_u], fun a ha hne ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    let r : ℕ := (m % (k : ℤ)).toNat
    have hr_lt : r < k := by
      have h1 : m % (k : ℤ) < k := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hkpos)
      have h0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hkpos.ne')
      omega
    have ha_eq : u ^ m = u ^ r := by
      have hm_mod : m = (k : ℤ) * (m / k) + m % k := (Int.mul_ediv_add_emod m k).symm
      have huk : u ^ (k : ℤ) = 1 := by simpa [zpow_natCast] using hu_pow_k
      conv_lhs => rw [hm_mod, zpow_add, zpow_mul, huk, one_zpow, one_mul]
      have h0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hkpos.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · exfalso; apply hne; rw [ha_eq, h0, pow_zero]
      · exact hpos
    rw [ha_eq]
    have his_pi : IsUnit (eR (((u ^ r : (ZMod v)ˣ) : ZMod v) - 1)) := by
      rw [Pi.isUnit_iff]
      intro p
      have hcoord : eR (((u ^ r : (ZMod v)ˣ) : ZMod v) - 1) p =
          ((u_p p ^ r : (ZMod (p.1 ^ (v.factorization p.1)))ˣ) :
            ZMod (p.1 ^ (v.factorization p.1))) - 1 := by
        rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply]
        have h1 : eR (((u ^ r : (ZMod v)ˣ) : ZMod v)) p =
            ((eU (u ^ r) p : (ZMod (p.1 ^ (v.factorization p.1)))ˣ) :
              ZMod (p.1 ^ (v.factorization p.1))) := rfl
        have h2 : eU (u ^ r) p = u_p p ^ r := by simp [u, map_pow]
        rw [h1, h2]
      rw [hcoord]
      refine hu_reg p (u_p p ^ r)
        ((Subgroup.zpowers (u_p p)).pow_mem (Subgroup.mem_zpowers (u_p p)) r) ?_
      intro h1
      have hdvd : k ∣ r := hu_ord p ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
      exact absurd (Nat.le_of_dvd hr_pos hdvd) (not_le_of_gt hr_lt)
    exact (MulEquiv.isUnit_map eR).mp his_pi

/-- **Corollary 1.2 (``, cyclic group `ZMod v`, Part 1)**: if `v > 1` and every prime
divisor of `v` is congruent to `1` modulo `k`, there exists a `(v, k, k - 1)`-DDF in `ZMod v`. -/
theorem furino_zmod_ddf {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ≡ 1 [MOD k]) :
    have : NeZero v := ⟨by omega⟩
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (ZMod v)),
      IsDisjointDifferenceFamily v k (k - 1) F := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨A, hAcard, hAreg⟩ := exists_zmod_semiregular_subgroup hv hmod
  obtain ⟨A', hA'card, hsemi⟩ := exists_semiregular_subgroup_of_unit A hAreg
  exact ⟨nonzeroAutOrbits A', inferInstance, fun B ↦ B.1,
    buratti_disjointDifferenceFamily A' (ZMod.card v) (hA'card.trans hAcard) hsemi⟩

/-- **Corollary 1.2 (``, cyclic group `ZMod v`, Part 2)**: under the additional
hypothesis `Odd (v * k)`, there exists a `(v, k, (k - 1) / 2)`-DDF in `ZMod v`. -/
theorem furino_zmod_ddf_half {v k : ℕ} (hv : 1 < v) (hvk : Odd (v * k))
    (hmod : ∀ p ∈ v.primeFactors, p ≡ 1 [MOD k]) :
    have : NeZero v := ⟨by omega⟩
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (ZMod v)),
      IsDisjointDifferenceFamily v k ((k - 1) / 2) F := by
  have : NeZero v := ⟨by omega⟩
  obtain ⟨A, hAcard, hAreg⟩ := exists_zmod_semiregular_subgroup hv hmod
  obtain ⟨A', hA'card, hsemi⟩ := exists_semiregular_subgroup_of_unit A hAreg
  obtain ⟨F₁, _, _, _, hF₁, _⟩ := buratti_disjointDifferenceFamily_split A'
    (ZMod.card v) (hA'card.trans hAcard) hvk hsemi
  exact ⟨F₁, inferInstance, fun B ↦ B.1, hF₁⟩

private lemma exists_piFiniteField_semiregular_subgroup {ι : Type*} [Nonempty ι]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] {k : ℕ} (hk : 0 < k)
    (hmod : ∀ i : ι, Fintype.card (F i) ≡ 1 [MOD k]) :
    ∃ A : Subgroup (∀ i, F i)ˣ,
      Nat.card A = k ∧ ∀ a ∈ A, a ≠ 1 → IsUnit ((a : ∀ i, F i) - 1) := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨⊥, Nat.card_unique, fun a ha hne ↦ False.elim (hne (Subgroup.mem_bot.mp ha))⟩
  · have hk2 : 2 ≤ k := by omega
    have hmem_i : ∀ i : ι, ∃ u_i : (F i)ˣ, orderOf u_i = k := by
      intro i
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (F i)ˣ)
      have hcard_i : 2 ≤ Fintype.card (F i) := Fintype.one_lt_card
      have hordg : orderOf g = Fintype.card (F i) - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hkdvd : k ∣ Fintype.card (F i) - 1 :=
        (Nat.modEq_iff_dvd' (by omega)).mp (hmod i).symm
      have hpos : orderOf g ≠ 0 := by rw [hordg]; omega
      exact ⟨g ^ (orderOf g / k), orderOf_pow_orderOf_div hpos (hordg ▸ hkdvd)⟩
    let u_i : ∀ i : ι, (F i)ˣ := fun i ↦ (hmem_i i).choose
    have hu_ord : ∀ i, orderOf (u_i i) = k := fun i ↦ (hmem_i i).choose_spec
    let u : (∀ i, F i)ˣ := MulEquiv.piUnits.symm u_i
    have hu_pow_k : u ^ k = 1 := by
      apply MulEquiv.piUnits.injective
      rw [map_pow, map_one]
      ext1 i
      rw [Pi.pow_apply, Pi.one_apply]
      have hcoord : MulEquiv.piUnits u i = u_i i := by simp [u]
      rw [hcoord, ← hu_ord i, pow_orderOf_eq_one]
    have hord_u : orderOf u = k := by
      rw [orderOf_eq_iff hk]
      refine ⟨hu_pow_k, fun m hm hmpos hpow ↦ ?_⟩
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hi0 : u_i i₀ ^ m = 1 := by
        have h := congrArg (fun x ↦ MulEquiv.piUnits x i₀) hpow
        simpa [u, map_pow] using h
      have hdvd : k ∣ m := hu_ord i₀ ▸ orderOf_dvd_iff_pow_eq_one.mpr hi0
      exact absurd (Nat.le_of_dvd hmpos hdvd) (not_le_of_gt hm)
    refine ⟨Subgroup.zpowers u, by rw [Nat.card_zpowers, hord_u], fun a ha hne ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    let r : ℕ := (m % (k : ℤ)).toNat
    have hr_lt : r < k := by
      have h1 : m % (k : ℤ) < k := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hk)
      have h0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hk.ne')
      omega
    have ha_eq : u ^ m = u ^ r := by
      have hm_mod : m = (k : ℤ) * (m / k) + m % k := (Int.mul_ediv_add_emod m k).symm
      have huk : u ^ (k : ℤ) = 1 := by simpa [zpow_natCast] using hu_pow_k
      conv_lhs => rw [hm_mod, zpow_add, zpow_mul, huk, one_zpow, one_mul]
      have h0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hk.ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · exfalso; apply hne; rw [ha_eq, h0, pow_zero]
      · exact hpos
    rw [ha_eq, Pi.isUnit_iff]
    intro i
    have hne1 : u_i i ^ r ≠ 1 := by
      intro h1
      have hdvd : k ∣ r := hu_ord i ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
      exact absurd (Nat.le_of_dvd hr_pos hdvd) (not_le_of_gt hr_lt)
    have hcoord :
        (((u ^ r : (∀ i, F i)ˣ) : ∀ i, F i) - 1) i = ((u_i i ^ r : (F i)ˣ) : F i) - 1 := by
      have h1 : (((u ^ r : (∀ i, F i)ˣ) : ∀ i, F i)) i =
          ((MulEquiv.piUnits (u ^ r) i : (F i)ˣ) : F i) := rfl
      have h2 : MulEquiv.piUnits (u ^ r) i = u_i i ^ r := by simp [u, map_pow]
      rw [Pi.sub_apply, Pi.one_apply, h1, h2]
    rw [hcoord, isUnit_iff_ne_zero, sub_ne_zero]
    exact fun h ↦ hne1 (Units.ext h)

/-- **Corollary 1.2 (``, finite product of finite fields, Part 1)**: for a nonempty
finite family of finite fields `F i` with `|F i| ≡ 1 [MOD k]`, there exists a
`(∏ i, |F i|, k, k - 1)`-DDF in `∀ i, F i`. -/
theorem furino_piFiniteField_ddf {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {k : ℕ} (hk : 0 < k) (hmod : ∀ i : ι, Fintype.card (F i) ≡ 1 [MOD k]) :
    ∃ (ι' : Type*) (_ : Fintype ι') (G' : ι' → Finset (∀ i, F i)),
      IsDisjointDifferenceFamily (Fintype.card (∀ i, F i)) k (k - 1) G' := by
  classical
  obtain ⟨A, hAcard, hAreg⟩ := exists_piFiniteField_semiregular_subgroup (F := F) hk hmod
  obtain ⟨A', hA'card, hsemi⟩ := exists_semiregular_subgroup_of_unit A hAreg
  let σ : ULift (Fin (Fintype.card (nonzeroAutOrbits A'))) ≃ nonzeroAutOrbits A' :=
    Equiv.ulift.trans (Fintype.equivFin (nonzeroAutOrbits A')).symm
  exact ⟨ULift (Fin (Fintype.card (nonzeroAutOrbits A'))), inferInstance,
    fun x ↦ (σ x).1, (isDisjointDifferenceFamily_comp_equiv_iff σ).mpr
      (buratti_disjointDifferenceFamily A' rfl (hA'card.trans hAcard) hsemi)⟩

/-- **Corollary 1.2 (``, finite product of finite fields, Part 2)**: under the
additional hypothesis `Odd (|∀ i, F i| * k)`, there exists a `(|∀ i, F i|, k, (k - 1) / 2)`-DDF
in `∀ i, F i`. -/
theorem furino_piFiniteField_ddf_half {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {k : ℕ} (hk : 0 < k) (hvk : Odd (Fintype.card (∀ i, F i) * k))
    (hmod : ∀ i : ι, Fintype.card (F i) ≡ 1 [MOD k]) :
    ∃ (ι' : Type*) (_ : Fintype ι') (G' : ι' → Finset (∀ i, F i)),
      IsDisjointDifferenceFamily (Fintype.card (∀ i, F i)) k ((k - 1) / 2) G' := by
  classical
  obtain ⟨A, hAcard, hAreg⟩ := exists_piFiniteField_semiregular_subgroup (F := F) hk hmod
  obtain ⟨A', hA'card, hsemi⟩ := exists_semiregular_subgroup_of_unit A hAreg
  obtain ⟨F₁, _, _, _, hF₁, _⟩ := buratti_disjointDifferenceFamily_split A' rfl
    (hA'card.trans hAcard) hvk hsemi
  let σ : ULift (Fin (Fintype.card F₁)) ≃ F₁ :=
    Equiv.ulift.trans (Fintype.equivFin F₁).symm
  exact ⟨ULift (Fin (Fintype.card F₁)), inferInstance,
    fun x ↦ (σ x).1, (isDisjointDifferenceFamily_comp_equiv_iff σ).mpr hF₁⟩

private lemma pos_of_primePower_modEq {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k]) : 0 < k := by
  by_contra hk0
  have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
  subst hkeq
  have hp_mem : v.minFac ∈ v.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), v.minFac_dvd, by omega⟩
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have he : 0 < v.factorization v.minFac :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact hp_mem))
  have hpow1 := hmod v.minFac hp_mem
  rw [Nat.modEq_zero_iff] at hpow1
  have hgt : 1 < v.minFac ^ (v.factorization v.minFac) := one_lt_pow₀ hp_prime.one_lt he.ne'
  omega

/-- **Corollary 1.2 (``, ring `R_v`, Part 1)**: if `v > 1` and every maximal
prime-power divisor of `v` is congruent to `1` modulo `k`, there exists a `(v, k, k - 1)`-DDF in
`RingOfPrimePowers v`. -/
theorem furino_ringOfPrimePowers_ddf {v k : ℕ} (hv : 1 < v)
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k]) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (RingOfPrimePowers v)),
      IsDisjointDifferenceFamily v k (k - 1) F := by
  classical
  have hkpos : 0 < k := pos_of_primePower_modEq hv hmod
  have _ : Nonempty v.primeFactors :=
    ⟨⟨v.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), v.minFac_dvd, by omega⟩⟩⟩
  have hcard_f : ∀ p : v.primeFactors, Fintype.card (PrimePowerField v p) ≡ 1 [MOD k] := by
    intro p
    rw [card_primePowerField p]
    exact hmod p.1 p.2
  obtain ⟨ι, _, G', hG'⟩ := furino_piFiniteField_ddf hkpos hcard_f
  have hcard_pi : Fintype.card (∀ p : v.primeFactors, PrimePowerField v p) = v := by
    rw [Fintype.card_congr (RingOfPrimePowers.equivPi v).symm.toEquiv,
      card_ringOfPrimePowers (by omega)]
  rw [hcard_pi] at hG'
  refine ⟨ι, inferInstance,
    fun i ↦ (G' i).map (RingOfPrimePowers.equivPi v).symm.toAddEquiv.toEmbedding, ?_⟩
  exact (isDisjointDifferenceFamily_map_addEquiv_iff
    (RingOfPrimePowers.equivPi v).symm.toAddEquiv).mpr hG'

/-- **Corollary 1.2 (``, ring `R_v`, Part 2)**: under the additional hypothesis
`Odd (v * k)`, there exists a `(v, k, (k - 1) / 2)`-DDF in `RingOfPrimePowers v`. -/
theorem furino_ringOfPrimePowers_ddf_half {v k : ℕ} (hv : 1 < v) (hvk : Odd (v * k))
    (hmod : ∀ p ∈ v.primeFactors, p ^ (v.factorization p) ≡ 1 [MOD k]) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Finset (RingOfPrimePowers v)),
      IsDisjointDifferenceFamily v k ((k - 1) / 2) F := by
  classical
  have hkpos : 0 < k := pos_of_primePower_modEq hv hmod
  have _ : Nonempty v.primeFactors :=
    ⟨⟨v.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), v.minFac_dvd, by omega⟩⟩⟩
  have hcard_f : ∀ p : v.primeFactors, Fintype.card (PrimePowerField v p) ≡ 1 [MOD k] := by
    intro p
    rw [card_primePowerField p]
    exact hmod p.1 p.2
  have hcard_pi : Fintype.card (∀ p : v.primeFactors, PrimePowerField v p) = v := by
    rw [Fintype.card_congr (RingOfPrimePowers.equivPi v).symm.toEquiv,
      card_ringOfPrimePowers (by omega)]
  have hvk_pi : Odd (Fintype.card (∀ p : v.primeFactors, PrimePowerField v p) * k) := by
    rwa [hcard_pi]
  obtain ⟨ι, _, G', hG'⟩ := furino_piFiniteField_ddf_half hkpos hvk_pi hcard_f
  rw [hcard_pi] at hG'
  refine ⟨ι, inferInstance,
    fun i ↦ (G' i).map (RingOfPrimePowers.equivPi v).symm.toAddEquiv.toEmbedding, ?_⟩
  exact (isDisjointDifferenceFamily_map_addEquiv_iff
    (RingOfPrimePowers.equivPi v).symm.toAddEquiv).mpr hG'

end FurinoCorollary

end Papers.arxiv_2103_00646
