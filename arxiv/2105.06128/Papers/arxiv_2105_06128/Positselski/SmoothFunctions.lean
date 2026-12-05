module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Ardakov, Peter Schneider, "The
   Bernstein center in natural characteristic", arXiv:2105.06128,
   https://arxiv.org/abs/2105.06128. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SmoothAdmissible.Abelian
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Regular

/-!
# Smooth Compactly Supported Functions and Coset Representations

This module formalizes the foundational smooth representation theory of locally profinite groups
from Section 1 and Section 2 of Ardakov and Schneider, *The Bernstein center in natural
characteristic* (`arXiv:2105.06128`), proved in Lean with standard Lean axioms.

It provides Van Dantzig's theorem, `SmoothCompactlySupported G k` (`C_c^∞(G, k)`), the smooth
left-regular, right-regular, and bi-regular representations in `ModG k G`, the coset
subrepresentations `C_c(G/U, k)`, and Frobenius reciprocity.

## Source correspondence

* `main.tex`:
  * Section 1: `SmoothCompactlySupported`, `charFun`, `ModG`.
  * Section 2 (first part): `leftRegularRep`, `rightRegularRep`, `biRegularRep`,
    `ccCosetSubrep`, `ccCosetObj`, `frobeniusCosetEquiv`.

## Formalization notes

None.
-/
public section

open CategoryTheory
open scoped Pointwise Topology

universe u v w

namespace Papers.arxiv_2105_06128

/-! ### 1. Locally Profinite Groups and Van Dantzig's Theorem -/

section LocallyProfinite
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- Every totally disconnected topological group is Hausdorff. -/
scoped instance t2Space_of_totallyDisconnectedSpace [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] : T2Space G :=
  IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton

/-- Van Dantzig's theorem: in a locally profinite group, every neighborhood of `1` contains a
compact open subgroup. -/
theorem exists_compact_openSubgroup_subset_nhds_one [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  have ht2 : T2Space G := t2Space_of_totallyDisconnectedSpace
  obtain ⟨O, hOU, hOopen, h1O⟩ := mem_nhds_iff.mp hU
  obtain ⟨L, hLcomp, h1intL, hLO⟩ := exists_compact_subset hOopen h1O
  obtain ⟨V, ⟨hVclosed, hVopen⟩, h1V, hVintL⟩ :=
    (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mp
      (inferInstance : ZeroDimensionalSpace G)).mem_nhds_iff.mp (isOpen_interior.mem_nhds h1intL)
  have hVL : V ⊆ L := hVintL.trans interior_subset
  have hVcomp : IsCompact V := hLcomp.of_isClosed_subset hVclosed hVL
  let W : Set G := {g : G | g • V ⊆ V}
  have h1W : (1 : G) ∈ W := by simp [W]
  have hWV : W ⊆ V := fun g hg ↦ by simpa using hg (Set.mem_smul_set.mpr ⟨1, h1V, mul_one g⟩)
  have hWmul : ∀ {a b : G}, a ∈ W → b ∈ W → a * b ∈ W := fun {a b} ha hb ↦ by
    change (a * b) • V ⊆ V; rw [mul_smul]; exact (Set.smul_set_mono hb).trans ha
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; intro g hg
    have hprod : ({g} : Set G) ×ˢ V ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' V := by
      rintro ⟨g', v⟩ ⟨hg', hv⟩; obtain rfl : g' = g := hg'
      exact hg (Set.mem_smul_set.mpr ⟨v, hv, rfl⟩)
    obtain ⟨O₁, _, hO₁open, _, hgO₁, hVO₂, hOO⟩ :=
      generalized_tube_lemma isCompact_singleton hVcomp (hVopen.preimage continuous_mul) hprod
    refine Filter.mem_of_superset (hO₁open.mem_nhds (hgO₁ (Set.mem_singleton g))) fun g' hg' ↦ ?_
    rintro _ ⟨v, hv, rfl⟩; exact @hOO (g', v) ⟨hg', hVO₂ hv⟩
  have hWclosed : IsClosed W := by
    have heq : W = ⋂ v ∈ V, (fun g : G ↦ g * v) ⁻¹' V := by
      ext g; simp [W, Set.subset_def, Set.mem_smul_set]
    rw [heq]; exact isClosed_biInter fun v _ ↦ hVclosed.preimage (continuous_mul_const v)
  let K : OpenSubgroup G :=
    { carrier := W ∩ W⁻¹
      mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
        ⟨hWmul ha1 hb1, by rw [Set.mem_inv, mul_inv_rev]; exact hWmul hb2 ha2⟩
      one_mem' := ⟨h1W, by simp [h1W]⟩
      inv_mem' := fun ⟨ha1, ha2⟩ ↦ ⟨ha2, by simpa using ha1⟩
      isOpen' := hWopen.inter hWopen.inv }
  have hKV : (K : Set G) ⊆ V := Set.inter_subset_left.trans hWV
  exact ⟨K, hVcomp.of_isClosed_subset (hWclosed.inter hWclosed.inv) hKV,
    hKV.trans (hVL.trans (hLO.trans hOU))⟩

/-- Every locally profinite group is a nonarchimedean topological group. -/
theorem nonarchimedeanGroup_of_locallyProfinite [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] : NonarchimedeanGroup G :=
  { is_nonarchimedean := fun _ hU ↦
      let ⟨K, _, hKU⟩ := exists_compact_openSubgroup_subset_nhds_one hU; ⟨K, hKU⟩ }

/-- Any open subgroup of a locally profinite group contains a compact open subgroup. -/
theorem exists_compact_openSubgroup_le [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (U : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ U := by
  obtain ⟨K, hKc, hKU⟩ := exists_compact_openSubgroup_subset_nhds_one (U.isOpen.mem_nhds U.one_mem)
  exact ⟨K, hKc, hKU⟩
end LocallyProfinite

/-! ### 2. Smooth Compactly Supported Functions `C_c^∞(X, k)` -/

section SmoothCompactlySupported
/-- The type `C_c^∞(X, k)` of locally constant functions `X → k` with compact support. -/
structure SmoothCompactlySupported (X : Type v) (k : Type u) [TopologicalSpace X] [Zero k] where
  /-- Underlying function `X → k`. -/
  toFun : X → k
  /-- Local constancy of the underlying function. -/
  isLocallyConstant' : IsLocallyConstant toFun
  /-- Compactness of the topological support. -/
  hasCompactSupport' : HasCompactSupport toFun

namespace SmoothCompactlySupported
section Basic
variable {X : Type v} {k : Type u} [TopologicalSpace X] [Zero k]
instance : FunLike (SmoothCompactlySupported X k) X k where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr
@[simp] theorem coe_mk (f : X → k) (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) :
    ⇑(⟨f, hlc, hcs⟩ : SmoothCompactlySupported X k) = f := rfl
@[ext] theorem ext {f g : SmoothCompactlySupported X k} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
theorem isLocallyConstant (f : SmoothCompactlySupported X k) : IsLocallyConstant f :=
  f.isLocallyConstant'
theorem hasCompactSupport (f : SmoothCompactlySupported X k) : HasCompactSupport f :=
  f.hasCompactSupport'
theorem isClosed_support_of_isLocallyConstant {f : X → k} (hf : IsLocallyConstant f) :
    IsClosed (Function.support f) := by
  have heq : (Function.support f)ᶜ = f ⁻¹' ({0} : Set k) := by ext x; simp [Function.mem_support]
  rw [← isOpen_compl_iff, heq]; exact hf {0}
@[simp] theorem tsupport_eq_support_of_isLocallyConstant {f : X → k} (hf : IsLocallyConstant f) :
    tsupport f = Function.support f := (isClosed_support_of_isLocallyConstant hf).closure_eq
theorem isCompact_support (f : SmoothCompactlySupported X k) : IsCompact (Function.support f) := by
  rw [← tsupport_eq_support_of_isLocallyConstant f.isLocallyConstant]; exact f.hasCompactSupport
end Basic

section Algebra
variable {X : Type v} {k : Type u} [TopologicalSpace X]
instance [Zero k] : Zero (SmoothCompactlySupported X k) :=
  ⟨⟨0, IsLocallyConstant.const 0, HasCompactSupport.zero⟩⟩
@[simp] theorem zero_apply [Zero k] (x : X) : (0 : SmoothCompactlySupported X k) x = 0 := rfl
instance [Zero k] : Inhabited (SmoothCompactlySupported X k) := ⟨0⟩
instance [AddZeroClass k] : Add (SmoothCompactlySupported X k) :=
  ⟨fun f g ↦ ⟨f + g, f.isLocallyConstant.comp₂ g.isLocallyConstant (· + ·),
    f.hasCompactSupport.add g.hasCompactSupport⟩⟩
@[simp] theorem add_apply [AddZeroClass k] (f g : SmoothCompactlySupported X k) (x : X) :
    (f + g) x = f x + g x := rfl
instance [AddGroup k] : Neg (SmoothCompactlySupported X k) :=
  ⟨fun f ↦ ⟨-f, f.isLocallyConstant.comp Neg.neg, f.hasCompactSupport.neg⟩⟩
@[simp] theorem neg_apply [AddGroup k] (f : SmoothCompactlySupported X k) (x : X) :
    (-f) x = -f x := rfl
instance [AddGroup k] : Sub (SmoothCompactlySupported X k) :=
  ⟨fun f g ↦ ⟨f - g, f.isLocallyConstant.comp₂ g.isLocallyConstant (· - ·),
    f.hasCompactSupport.sub g.hasCompactSupport⟩⟩
@[simp] theorem sub_apply [AddGroup k] (f g : SmoothCompactlySupported X k) (x : X) :
    (f - g) x = f x - g x := rfl
instance {R : Type*} [Zero k] [SMulZeroClass R k] : SMul R (SmoothCompactlySupported X k) :=
  ⟨fun r f ↦ ⟨r • f, f.isLocallyConstant.comp (r • ·), f.hasCompactSupport.smul_left⟩⟩
@[simp] theorem smul_apply {R : Type*} [Zero k] [SMulZeroClass R k] (r : R)
    (f : SmoothCompactlySupported X k) (x : X) : (r • f) x = r • f x := rfl
instance [AddCommMonoid k] : AddCommMonoid (SmoothCompactlySupported X k) :=
  Function.Injective.addCommMonoid DFunLike.coe DFunLike.coe_injective rfl (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl
instance [AddCommGroup k] : AddCommGroup (SmoothCompactlySupported X k) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
instance {R : Type*} [Semiring R] [AddCommMonoid k] [Module R k] :
    Module R (SmoothCompactlySupported X k) :=
  Function.Injective.module R
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective fun _ _ ↦ rfl
@[simp] theorem finset_sum_apply [AddCommMonoid k] {ι : Type*} (s : Finset ι)
    (f : ι → SmoothCompactlySupported X k) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- When `X` is compact, `C_c^∞(X, k)` is canonically `k`-linearly isomorphic to
`LocallyConstant X k`. -/
@[expose] def equivLocallyConstantOfCompact [CompactSpace X] [CommSemiring k] :
    SmoothCompactlySupported X k ≃ₗ[k] LocallyConstant X k where
  toFun f := ⟨f, f.isLocallyConstant⟩
  invFun f := ⟨f, f.isLocallyConstant, HasCompactSupport.of_compactSpace f⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' _ _ := LocallyConstant.ext fun _ ↦ rfl
end Algebra

section CharFun
variable {X : Type v} [TopologicalSpace X]
/-- Characteristic function of a clopen compact subset `C ⊆ X` in `C_c^∞(X, k)`. -/
@[expose] noncomputable def charFunOfClopen (k : Type u) [Zero k] [One k] (C : Set X)
    (hC_clopen : IsClopen C) (hC_compact : IsCompact C) : SmoothCompactlySupported X k where
  toFun := Set.indicator C (fun _ ↦ (1 : k))
  isLocallyConstant' := fun s ↦ by
    classical
    by_cases h0 : (0 : k) ∈ s <;> by_cases h1 : (1 : k) ∈ s
    · convert isOpen_univ; ext x; by_cases hx : x ∈ C <;> simp [hx, h0, h1]
    · convert hC_clopen.isClosed.isOpen_compl; ext x; by_cases hx : x ∈ C <;> simp [hx, h0, h1]
    · convert hC_clopen.isOpen; ext x; by_cases hx : x ∈ C <;> simp [hx, h0, h1]
    · convert isOpen_empty; ext x; by_cases hx : x ∈ C <;> simp [hx, h0, h1]
  hasCompactSupport' :=
    HasCompactSupport.intro' hC_compact hC_clopen.isClosed fun _ hx ↦ Set.indicator_of_notMem hx _
/-- Characteristic function `1_C ∈ C_c^∞(X, k)` of a compact open subset `C ⊆ X` of a Hausdorff
space `X`. -/
@[expose] noncomputable def charFun (k : Type u) [Zero k] [One k] [T2Space X] (C : Set X)
    (hC_open : IsOpen C) (hC_compact : IsCompact C) : SmoothCompactlySupported X k :=
  charFunOfClopen k C ⟨hC_compact.isClosed, hC_open⟩ hC_compact
@[simp, grind =] theorem charFun_apply (k : Type u) [Zero k] [One k] [T2Space X] (C : Set X)
    (hC_open : IsOpen C) (hC_compact : IsCompact C) (x : X) [Decidable (x ∈ C)] :
    charFun k C hC_open hC_compact x = if x ∈ C then (1 : k) else 0 := by
  change Set.indicator C (fun _ ↦ (1 : k)) x = _
  split_ifs with h <;> [exact Set.indicator_of_mem h _; exact Set.indicator_of_notMem h _]
end CharFun
end SmoothCompactlySupported
end SmoothCompactlySupported

/-! ### 3. Regular Representations on `C_c^∞(G, k)` and Smoothness -/

section RegularRepresentations
/-- The abelian category `Mod(G)` of smooth `k`-linear representations of `G` with underlying
module in universe `max u v`. -/
abbrev ModG (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G] :
    Type (max u v + 1) := Rep.Smooth.{u, v, max u v} k G

private def invHomeomorph (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    G ≃ₜ G where
  toFun := Inv.inv; invFun := Inv.inv; left_inv := inv_inv; right_inv := inv_inv
  continuous_toFun := continuous_inv; continuous_invFun := continuous_inv

section Actions
variable (k : Type u) (G : Type v) [CommRing k] [Group G] [TopologicalSpace G]

/-- Left-regular representation `G_ℓ` on `C_c^∞(G, k)` given by `(g • F)(x) = F(g⁻¹ * x)`. -/
@[expose] def leftRegularRep [IsTopologicalGroup G] :
    Representation k G (SmoothCompactlySupported G k) where
  toFun g :=
    { toFun := fun F ↦
        { toFun := fun x ↦ F (g⁻¹ * x)
          isLocallyConstant' := F.isLocallyConstant.comp_continuous
            (continuous_const.mul continuous_id)
          hasCompactSupport' := F.hasCompactSupport.comp_isClosedEmbedding
            (Homeomorph.mulLeft g⁻¹).isClosedEmbedding }
      map_add' := fun _ _ ↦ SmoothCompactlySupported.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ SmoothCompactlySupported.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun F ↦ SmoothCompactlySupported.ext fun x ↦ by
    change F ((1 : G)⁻¹ * x) = F x; rw [inv_one, one_mul]
  map_mul' g₁ g₂ := LinearMap.ext fun F ↦ SmoothCompactlySupported.ext fun x ↦ by
    change F ((g₁ * g₂)⁻¹ * x) = F (g₂⁻¹ * (g₁⁻¹ * x)); rw [mul_inv_rev, mul_assoc]

/-- Right-regular representation `G_r` on `C_c^∞(G, k)` given by `(g • F)(x) = F(x * g)`. -/
@[expose] def rightRegularRep [IsTopologicalGroup G] :
    Representation k G (SmoothCompactlySupported G k) where
  toFun g :=
    { toFun := fun F ↦
        { toFun := fun x ↦ F (x * g)
          isLocallyConstant' := F.isLocallyConstant.comp_continuous
            (continuous_id.mul continuous_const)
          hasCompactSupport' := F.hasCompactSupport.comp_isClosedEmbedding
            (Homeomorph.mulRight g).isClosedEmbedding }
      map_add' := fun _ _ ↦ SmoothCompactlySupported.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ SmoothCompactlySupported.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun F ↦ SmoothCompactlySupported.ext fun x ↦ by
    change F (x * 1) = F x; rw [mul_one]
  map_mul' g₁ g₂ := LinearMap.ext fun F ↦ SmoothCompactlySupported.ext fun x ↦ by
    change F (x * (g₁ * g₂)) = F (x * g₁ * g₂); rw [mul_assoc]

/-- Bi-regular representation of `G × G` on `C_c^∞(G, k)` given by
`((g₁, g₂) • F)(x) = F(g₁⁻¹ * x * g₂)`. -/
@[expose] def biRegularRep [IsTopologicalGroup G] :
    Representation k (G × G) (SmoothCompactlySupported G k) where
  toFun p :=
    { toFun := fun F ↦
        { toFun := fun x ↦ F (p.1⁻¹ * x * p.2)
          isLocallyConstant' := F.isLocallyConstant.comp_continuous
            ((continuous_const.mul continuous_id).mul continuous_const)
          hasCompactSupport' := F.hasCompactSupport.comp_isClosedEmbedding
            ((Homeomorph.mulLeft p.1⁻¹).trans (Homeomorph.mulRight p.2)).isClosedEmbedding }
      map_add' := fun _ _ ↦ SmoothCompactlySupported.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ SmoothCompactlySupported.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun F ↦ SmoothCompactlySupported.ext fun x ↦ by
    change F ((1 : G)⁻¹ * x * 1) = F x; rw [inv_one, one_mul, mul_one]
  map_mul' p₁ p₂ := LinearMap.ext fun F ↦ SmoothCompactlySupported.ext fun x ↦ by
    change F ((p₁.1 * p₂.1)⁻¹ * x * (p₁.2 * p₂.2)) = F (p₂.1⁻¹ * (p₁.1⁻¹ * x * p₁.2) * p₂.2)
    simp only [mul_inv_rev, mul_assoc]

variable {k G}
@[simp, grind =] theorem leftRegularRep_apply [IsTopologicalGroup G] (g : G)
    (F : SmoothCompactlySupported G k) (x : G) : leftRegularRep k G g F x = F (g⁻¹ * x) := rfl
@[simp, grind =] theorem rightRegularRep_apply [IsTopologicalGroup G] (g : G)
    (F : SmoothCompactlySupported G k) (x : G) : rightRegularRep k G g F x = F (x * g) := rfl
@[simp, grind =] theorem biRegularRep_apply [IsTopologicalGroup G] (p : G × G)
    (F : SmoothCompactlySupported G k) (x : G) :
    biRegularRep k G p F x = F (p.1⁻¹ * x * p.2) := rfl
@[simp] theorem biRegularRep_inl [IsTopologicalGroup G] (g : G)
    (F : SmoothCompactlySupported G k) : biRegularRep k G (g, 1) F = leftRegularRep k G g F := by
  ext x; simp
@[simp] theorem biRegularRep_inr [IsTopologicalGroup G] (g : G)
    (F : SmoothCompactlySupported G k) : biRegularRep k G (1, g) F = rightRegularRep k G g F := by
  ext x; simp
theorem leftRegularRep_comm_rightRegularRep [IsTopologicalGroup G] (g₁ g₂ : G)
    (F : SmoothCompactlySupported G k) :
    leftRegularRep k G g₁ (rightRegularRep k G g₂ F) =
      rightRegularRep k G g₂ (leftRegularRep k G g₁ F) := by ext x; simp [mul_assoc]
end Actions

section Smoothness
variable {k : Type u} {G : Type v} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Every `F : SmoothCompactlySupported G k` is fixed by a compact open subgroup under right
translation. -/
theorem exists_compact_openSubgroup_rightInv (F : SmoothCompactlySupported G k) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ∀ u ∈ U, rightRegularRep k G u F = F := by
  have hcover : ∀ x : G, ∃ V : OpenSubgroup G, IsCompact (V : Set G) ∧
      ∀ y ∈ (x • (V : Set G)), F y = F x := fun x ↦ by
    obtain ⟨O, hOopen, hxO, hFO⟩ := F.isLocallyConstant.exists_open x
    obtain ⟨V, hVc, hVO⟩ := exists_compact_openSubgroup_subset_nhds_one
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (hOopen.mem_nhds (by simpa using hxO)))
    exact ⟨V, hVc, fun y hy ↦ by
      rcases Set.mem_smul_set.mp hy with ⟨v, hv, rfl⟩; exact hFO _ (hVO hv)⟩
  choose V hVc hVF using hcover
  let _ : DecidableEq G := Classical.decEq G
  obtain ⟨s, hs⟩ := F.isCompact_support.elim_finite_subcover (fun x : G ↦ x • (V x : Set G))
    (fun x ↦ (V x).isOpen.smul x) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, (V x).one_mem, mul_one x⟩
  let W : OpenSubgroup G := s.inf V
  have hW_le : ∀ c ∈ s, W ≤ V c := fun c hc ↦ Finset.inf_le hc
  obtain ⟨U₀, hU₀c, _⟩ := exists_compact_openSubgroup_subset_nhds_one
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let U : OpenSubgroup G := U₀ ⊓ W
  refine ⟨U, hU₀c.of_isClosed_subset U.isClosed Set.inter_subset_left, fun u hu ↦
    SmoothCompactlySupported.ext fun g ↦ ?_⟩
  have hgu : ∀ x : G, ∀ w ∈ W, x ∈ Function.support F → F (x * w) = F x := fun x w hw hx ↦ by
    obtain ⟨c, hcs, hxc⟩ := Set.mem_iUnion₂.mp (hs hx)
    rcases Set.mem_smul_set.mp hxc with ⟨v, hv, rfl⟩
    have hcv : c * v * w ∈ c • (V c : Set G) := by
      rw [mul_assoc]; exact Set.mem_smul_set.mpr ⟨v * w, (V c).mul_mem hv (hW_le c hcs hw), rfl⟩
    exact (hVF c _ hcv).trans (hVF c _ ⟨v, hv, rfl⟩).symm
  rw [rightRegularRep_apply]
  by_cases hg : g ∈ Function.support F
  · exact hgu g u hu.2 hg
  · by_cases hgu_mem : g * u ∈ Function.support F
    · exfalso; have heq := hgu (g * u) u⁻¹ (W.inv_mem hu.2) hgu_mem
      rw [mul_inv_cancel_right] at heq
      exact hg (Function.mem_support.mpr (heq ▸ Function.mem_support.mp hgu_mem))
    · rw [Function.notMem_support.mp hg, Function.notMem_support.mp hgu_mem]

/-- Every `F : SmoothCompactlySupported G k` is fixed by a compact open subgroup under left
translation. -/
theorem exists_compact_openSubgroup_leftInv (F : SmoothCompactlySupported G k) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ∀ u ∈ U, leftRegularRep k G u F = F := by
  let F' : SmoothCompactlySupported G k :=
    { toFun := fun x ↦ F x⁻¹
      isLocallyConstant' := F.isLocallyConstant.comp_continuous continuous_inv
      hasCompactSupport' := F.hasCompactSupport.comp_isClosedEmbedding
        (invHomeomorph G).isClosedEmbedding }
  obtain ⟨U, hUc, hU⟩ := exists_compact_openSubgroup_rightInv F'
  refine ⟨U, hUc, fun u hu ↦ SmoothCompactlySupported.ext fun x ↦ ?_⟩
  have hx := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ x⁻¹) (hU u hu)
  rw [rightRegularRep_apply] at hx; simpa [F', leftRegularRep_apply, mul_inv_rev] using hx

theorem isSmooth_rightRegularRep : (rightRegularRep k G).IsSmooth :=
  Representation.isSmooth_iff.mpr fun F ↦
    let ⟨U, _, hU⟩ := exists_compact_openSubgroup_rightInv F; ⟨U, hU⟩
theorem isSmooth_leftRegularRep : (leftRegularRep k G).IsSmooth :=
  Representation.isSmooth_iff.mpr fun F ↦
    let ⟨U, _, hU⟩ := exists_compact_openSubgroup_leftInv F; ⟨U, hU⟩
theorem isSmooth_biRegularRep : (biRegularRep k G).IsSmooth :=
  Representation.isSmooth_iff.mpr fun F ↦ by
    obtain ⟨U₁, _, hU₁⟩ := exists_compact_openSubgroup_leftInv F
    obtain ⟨U₂, _, hU₂⟩ := exists_compact_openSubgroup_rightInv F
    refine ⟨U₁.prod U₂, fun p hp ↦ SmoothCompactlySupported.ext fun x ↦ ?_⟩
    have h2 := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ (p.1⁻¹ * x)) (hU₂ p.2 hp.2)
    have h1 := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ x) (hU₁ p.1 hp.1)
    rw [rightRegularRep_apply] at h2; rw [leftRegularRep_apply] at h1; exact h2.trans h1

variable (k G)
/-- `C_c^∞(G, k)` viewed as an object of `ModG k G` via the left-regular action `G_ℓ`. -/
abbrev ccSmoothLeftObj : ModG k G :=
  ⟨Rep.of (leftRegularRep k G), isSmooth_leftRegularRep⟩
/-- `C_c^∞(G, k)` viewed as an object of `ModG k G` via the right-regular action `G_r`. -/
abbrev ccSmoothRightObj : ModG k G :=
  ⟨Rep.of (rightRegularRep k G), isSmooth_rightRegularRep⟩
/-- `C_c^∞(G, k)` viewed as an object of `ModG k (G × G)` via the bi-regular action `G_ℓ × G_r`. -/
abbrev ccSmoothBiObj : ModG k (G × G) :=
  ⟨Rep.of (biRegularRep k G), isSmooth_biRegularRep⟩

/-- Right translation by `g : G` as a morphism `ccSmoothLeftObj k G ⟶ ccSmoothLeftObj k G`. -/
@[expose] def rightTranslateHom (g : G) : ccSmoothLeftObj k G ⟶ ccSmoothLeftObj k G :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := rightRegularRep k G g
      isIntertwining' := fun x ↦ LinearMap.ext fun F ↦
        (leftRegularRep_comm_rightRegularRep x g F).symm }

/-- Left translation by `g : G` as a morphism `ccSmoothRightObj k G ⟶ ccSmoothRightObj k G`. -/
@[expose] def leftTranslateHom (g : G) : ccSmoothRightObj k G ⟶ ccSmoothRightObj k G :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := leftRegularRep k G g
      isIntertwining' := fun x ↦ LinearMap.ext fun F ↦ leftRegularRep_comm_rightRegularRep g x F }
end Smoothness
end RegularRepresentations

/-! ### 4. Coset Subrepresentations `C_c(G/U, k)`, Spanning, and Frobenius Reciprocity -/

section CosetRepresentations
private lemma mem_smul_set_subgroup {G : Type v} [Group G] {x y : G} {U : Subgroup G} :
    y ∈ x • (U : Set G) ↔ x⁻¹ * y ∈ U :=
  ⟨fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa using hu,
    fun hy ↦ ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩⟩

variable {k : Type u} {G : Type v} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TotallyDisconnectedSpace G]

section CosetCharFun
variable (k)
/-- Characteristic function `1_{xU} ∈ C_c^∞(G, k)` of a left coset `xU`. -/
noncomputable def charFunLeftCoset (x : G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    SmoothCompactlySupported G k :=
  SmoothCompactlySupported.charFun k (x • (U : Set G)) (U.isOpen.smul x) (hU.smul x)
/-- Characteristic function `1_{Ux} ∈ C_c^∞(G, k)` of a right coset `Ux`. -/
noncomputable def charFunRightCoset (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (x : G) :
    SmoothCompactlySupported G k :=
  SmoothCompactlySupported.charFun k (⇑(Homeomorph.mulRight x) '' (U : Set G))
    ((Homeomorph.mulRight x).isOpenMap _ U.isOpen) (hU.image (Homeomorph.mulRight x).continuous)

variable {k}
@[simp] theorem charFunLeftCoset_one (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    charFunLeftCoset k 1 U hU = SmoothCompactlySupported.charFun k (U : Set G) U.isOpen hU := by
  ext y; classical simp [charFunLeftCoset]
@[simp] theorem charFunRightCoset_one (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) :
    charFunRightCoset k U hU 1 = SmoothCompactlySupported.charFun k (U : Set G) U.isOpen hU := by
  ext y; classical simp [charFunRightCoset, Homeomorph.mulRight]

theorem charFunLeftCoset_apply (x : G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (y : G)
    [Decidable (x⁻¹ * y ∈ U)] : charFunLeftCoset k x U hU y = if x⁻¹ * y ∈ U then 1 else 0 := by
  classical
  change SmoothCompactlySupported.charFun k (x • (U : Set G)) _ _ y = _
  rw [SmoothCompactlySupported.charFun_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (mem_smul_set_subgroup.mp h1))
  · exact False.elim (h1 (mem_smul_set_subgroup.mpr h2))
  · rfl

theorem charFunRightCoset_apply (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (x y : G)
    [Decidable (y * x⁻¹ ∈ U)] : charFunRightCoset k U hU x y = if y * x⁻¹ ∈ U then 1 else 0 := by
  classical
  have hmem : y ∈ ⇑(Homeomorph.mulRight x) '' (U : Set G) ↔ y * x⁻¹ ∈ U :=
    ⟨fun ⟨u, hu, hy⟩ ↦ by subst hy; simpa [Homeomorph.mulRight] using hu,
      fun h ↦ ⟨y * x⁻¹, h, by simp [Homeomorph.mulRight]⟩⟩
  change SmoothCompactlySupported.charFun k (⇑(Homeomorph.mulRight x) '' (U : Set G)) _ _ y = _
  rw [SmoothCompactlySupported.charFun_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hmem.mp h1))
  · exact False.elim (h1 (hmem.mpr h2))
  · rfl

@[simp] theorem leftRegularRep_charFunLeftCoset (g x : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    leftRegularRep k G g (charFunLeftCoset k x U hU) = charFunLeftCoset k (g * x) U hU := by
  classical
  ext y
  rw [leftRegularRep_apply, charFunLeftCoset_apply, charFunLeftCoset_apply, mul_inv_rev, mul_assoc]
@[simp] theorem rightRegularRep_charFunLeftCoset_of_mem {u : G} (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (hu : u ∈ U) (x : G) :
    rightRegularRep k G u (charFunLeftCoset k x U hU) = charFunLeftCoset k x U hU := by
  classical
  ext y
  rw [rightRegularRep_apply, charFunLeftCoset_apply, charFunLeftCoset_apply, ← mul_assoc]
  have heq : x⁻¹ * y * u ∈ U ↔ x⁻¹ * y ∈ U :=
    ⟨fun h ↦ by simpa using U.mul_mem h (U.inv_mem hu), fun h ↦ U.mul_mem h hu⟩
  simp only [heq]
@[simp] theorem rightRegularRep_charFunRightCoset (g x : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) :
    rightRegularRep k G g (charFunRightCoset k U hU x) = charFunRightCoset k U hU (x * g⁻¹) := by
  classical
  ext y
  rw [rightRegularRep_apply, charFunRightCoset_apply, charFunRightCoset_apply, mul_inv_rev, inv_inv,
    mul_assoc]
@[simp] theorem leftRegularRep_charFunRightCoset_of_mem {u : G} (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (hu : u ∈ U) (x : G) :
    leftRegularRep k G u (charFunRightCoset k U hU x) = charFunRightCoset k U hU x := by
  classical
  ext y
  rw [leftRegularRep_apply, charFunRightCoset_apply, charFunRightCoset_apply, mul_assoc]
  have heq : u⁻¹ * (y * x⁻¹) ∈ U ↔ y * x⁻¹ ∈ U :=
    ⟨fun h ↦ by simpa using U.mul_mem hu h, fun h ↦ U.mul_mem (U.inv_mem hu) h⟩
  simp only [heq]
end CosetCharFun

section CosetSubrep
section SubrepDefs
omit [TotallyDisconnectedSpace G]
variable (k G)
/-- The `G_ℓ`-subrepresentation `C_c(G/U, k) = C_c^∞(G, k)^{U_r}` of `leftRegularRep k G`. -/
@[expose] def ccCosetSubrep (U : OpenSubgroup G) : Subrepresentation (leftRegularRep k G) where
  toSubmodule :=
    { carrier := {F : SmoothCompactlySupported G k | ∀ u ∈ U, rightRegularRep k G u F = F}
      zero_mem' := fun u _ ↦ map_zero _
      add_mem' := fun {F₁ F₂} h₁ h₂ u hu ↦ by
        change rightRegularRep k G u (F₁ + F₂) = F₁ + F₂; rw [map_add, h₁ u hu, h₂ u hu]
      smul_mem' := fun c F h u hu ↦ by
        change rightRegularRep k G u (c • F) = c • F; rw [map_smul, h u hu] }
  apply_mem_toSubmodule g F hF u hu := by
    change rightRegularRep k G u (leftRegularRep k G g F) = leftRegularRep k G g F
    rw [← leftRegularRep_comm_rightRegularRep, hF u hu]
variable {k G}
@[simp] theorem mem_ccCosetSubrep_iff (U : OpenSubgroup G) (F : SmoothCompactlySupported G k) :
    F ∈ ccCosetSubrep k G U ↔ ∀ u ∈ U, rightRegularRep k G u F = F := Iff.rfl
end SubrepDefs

theorem charFunLeftCoset_mem_ccCosetSubrep (x : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) : charFunLeftCoset k x U hU ∈ ccCosetSubrep k G U :=
  fun _ hu ↦ rightRegularRep_charFunLeftCoset_of_mem U hU hu x

/-- Every element of `C_c(G/U, k)` is a finite `k`-linear combination of characteristic functions
`charFunLeftCoset k x U hU` of left cosets `xU`. -/
theorem exists_finset_sum_charFunLeftCoset (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (F : SmoothCompactlySupported G k) (hF : F ∈ ccCosetSubrep k G U) :
    ∃ s : Finset G, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (x • (U : Set G)) (y • (U : Set G))) ∧
      F = ∑ x ∈ s, F x • charFunLeftCoset k x U hU := by
  classical
  obtain ⟨t, ht⟩ := F.isCompact_support.elim_finite_subcover (fun x : G ↦ x • (U : Set G))
    (fun x ↦ U.isOpen.smul x) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, U.one_mem, mul_one x⟩
  let s : Finset G := (t.image (QuotientGroup.mk (s := U.toSubgroup))).image Quotient.out
  have hdisj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (x • (U : Set G)) (y • (U : Set G)) := by
    intro x hx y hy hne
    obtain ⟨qx, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨qy, _, rfl⟩ := Finset.mem_image.mp hy
    refine Set.disjoint_left.mpr fun z hzx hzy ↦ hne <| congrArg Quotient.out ?_
    have hrel : qx.out⁻¹ * qy.out ∈ U := by
      simpa [mul_assoc] using U.mul_mem (mem_smul_set_subgroup.mp hzx)
        (U.inv_mem (mem_smul_set_subgroup.mp hzy))
    rw [← QuotientGroup.out_eq' qx, ← QuotientGroup.out_eq' qy]; exact QuotientGroup.eq.mpr hrel
  refine ⟨s, hdisj, SmoothCompactlySupported.ext fun y ↦ ?_⟩
  rw [SmoothCompactlySupported.finset_sum_apply]
  have hval : ∀ x : G, y ∈ x • (U : Set G) → F y = F x := fun x hxy ↦ by
    rcases Set.mem_smul_set.mp hxy with ⟨u, hu, rfl⟩
    exact congrArg (fun φ : SmoothCompactlySupported G k ↦ φ x) (hF u hu)
  by_cases hy : y ∈ Function.support F
  · obtain ⟨x₀, hx₀t, hyx₀⟩ := Set.mem_iUnion₂.mp (ht hy)
    let q₀ : G ⧸ U.toSubgroup := QuotientGroup.mk x₀
    have hq₀out : q₀.out ∈ s := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx₀t)
    have hyq₀ : y ∈ q₀.out • (U : Set G) := mem_smul_set_subgroup.mpr <| by
      have hsame : x₀⁻¹ * q₀.out ∈ U := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀).symm
      simpa [mul_assoc] using U.mul_mem (U.inv_mem hsame) (mem_smul_set_subgroup.mp hyx₀)
    rw [Finset.sum_eq_single q₀.out]
    · simp only [SmoothCompactlySupported.smul_apply, smul_eq_mul, charFunLeftCoset_apply]
      split_ifs with hmem
      · rw [mul_one, hval q₀.out hyq₀]
      · exact False.elim (hmem (mem_smul_set_subgroup.mp hyq₀))
    · intro x hxs hne
      simp only [SmoothCompactlySupported.smul_apply, smul_eq_mul, charFunLeftCoset_apply]
      split_ifs with hxu
      · exact False.elim (Set.disjoint_left.mp (hdisj x hxs q₀.out hq₀out hne)
          (mem_smul_set_subgroup.mpr hxu) hyq₀)
      · rw [mul_zero]
    · exact fun hnot ↦ False.elim (hnot hq₀out)
  · rw [Function.notMem_support.mp hy]; symm; refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [SmoothCompactlySupported.smul_apply, smul_eq_mul, charFunLeftCoset_apply]
    split_ifs with hxu
    · rw [← hval x (mem_smul_set_subgroup.mpr hxu), Function.notMem_support.mp hy, zero_mul]
    · rw [mul_zero]

/-- Every left-`U`-invariant element of `C_c^∞(G, k)` is a finite `k`-linear combination of
characteristic functions `charFunRightCoset k U hU x` of right cosets `Ux`. -/
theorem exists_finset_sum_charFunRightCoset (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (F : SmoothCompactlySupported G k) (hF : ∀ u ∈ U, leftRegularRep k G u F = F) :
    ∃ s : Finset G, F = ∑ x ∈ s, F x • charFunRightCoset k U hU x := by
  classical
  let F' : SmoothCompactlySupported G k :=
    { toFun := fun x ↦ F x⁻¹
      isLocallyConstant' := F.isLocallyConstant.comp_continuous continuous_inv
      hasCompactSupport' := F.hasCompactSupport.comp_isClosedEmbedding
        (invHomeomorph G).isClosedEmbedding }
  have hF' : F' ∈ ccCosetSubrep k G U := fun u hu ↦ SmoothCompactlySupported.ext fun x ↦ by
    have hx := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ x⁻¹) (hF u hu)
    rw [leftRegularRep_apply] at hx; simpa [F', rightRegularRep_apply, mul_inv_rev] using hx
  obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset U hU F' hF'
  refine ⟨s.image Inv.inv, SmoothCompactlySupported.ext fun y ↦ ?_⟩
  have hsy := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ y⁻¹) hs
  simp only [SmoothCompactlySupported.finset_sum_apply, SmoothCompactlySupported.smul_apply,
    smul_eq_mul, charFunLeftCoset_apply] at hsy
  change F y⁻¹⁻¹ = _ at hsy; rw [inv_inv] at hsy
  rw [SmoothCompactlySupported.finset_sum_apply, hsy,
    Finset.sum_image (fun _ _ _ _ h ↦ inv_injective h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmem : y * x ∈ U ↔ x⁻¹ * y⁻¹ ∈ U :=
    ⟨fun h ↦ by simpa [mul_inv_rev] using U.inv_mem h,
      fun h ↦ by simpa [mul_inv_rev] using U.inv_mem h⟩
  simp only [SmoothCompactlySupported.smul_apply, smul_eq_mul, charFunRightCoset_apply, inv_inv,
    hmem]; rfl

variable [LocallyCompactSpace G]
variable (k G)
/-- `C_c(G/U, k)` bundled as an object of `ModG k G`. -/
abbrev ccCosetObj (U : OpenSubgroup G) : ModG k G :=
  Rep.Smooth.ofSubrepresentation (ccSmoothLeftObj k G) (ccCosetSubrep k G U)
/-- Canonical inclusion `C_c(G/U, k) ⟶ C_c^∞(G, k)` in `ModG k G`. -/
@[expose] def ccCosetSubtype (U : OpenSubgroup G) : ccCosetObj k G U ⟶ ccSmoothLeftObj k G :=
  ObjectProperty.homMk (Rep.ofHom (ccCosetSubrep k G U).subtype)
/-- Canonical inclusion `C_c(G/U₂, k) ⟶ C_c(G/U₁, k)` when `U₁ ≤ U₂`. -/
@[expose] def ccCosetIncl {U₁ U₂ : OpenSubgroup G} (h : U₁ ≤ U₂) :
    ccCosetObj k G U₂ ⟶ ccCosetObj k G U₁ :=
  ObjectProperty.homMk (Rep.ofHom (Subrepresentation.inclusion fun _ hF u hu ↦ hF u (h hu)))

variable {k G}
lemma ccCosetObj_coe_finset_sum_smul {U : OpenSubgroup G} (s : Finset G)
    (c : G → k) (f : G → (ccCosetObj k G U).obj.V) :
    (∑ x ∈ s, c x • f x).1 = ∑ x ∈ s, c x • (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change c a • (f a).1 + (∑ x ∈ s, c x • f x).1 = c a • (f a).1 + ∑ x ∈ s, c x • (f x).1
    rw [ih]
end CosetSubrep

section FrobeniusReciprocity
variable [LocallyCompactSpace G]
omit [TotallyDisconnectedSpace G] [LocallyCompactSpace G] in
private theorem finite_support_quotient_of_mem_ccCoset {k' : Type*} [Zero k']
    (U : OpenSubgroup G) (F : SmoothCompactlySupported G k') :
    (Function.support (fun q : G ⧸ U.toSubgroup ↦ F q.out)).Finite := by
  have hcomp : IsCompact (QuotientGroup.mk '' Function.support F : Set (G ⧸ U.toSubgroup)) :=
    F.isCompact_support.image QuotientGroup.continuous_mk
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology_iff.mpr U.isOpen
  exact hcomp.finite_of_discrete.subset fun q hq ↦ ⟨q.out, hq, QuotientGroup.out_eq' q⟩

variable (k G)
/-- Frobenius reciprocity map `ccCosetObj k G U ⟶ V` associated to a `U`-invariant vector
`v ∈ V^U`. -/
noncomputable def frobeniusCosetMap (U : OpenSubgroup G) (V : ModG k G) (v : V.obj.V)
    (hv : ∀ u ∈ U, V.obj.ρ u v = v) : ccCosetObj k G U ⟶ V :=
  let toLin : (ccCosetSubrep k G U).toSubmodule →ₗ[k] V.obj.V :=
    { toFun := fun F ↦ ∑ᶠ q : G ⧸ U.toSubgroup, (F : SmoothCompactlySupported G k) q.out •
        V.obj.ρ q.out v
      map_add' := fun F₁ F₂ ↦ by
        simp_rw [Submodule.coe_add, SmoothCompactlySupported.add_apply, add_smul]
        exact finsum_add_distrib
          ((finite_support_quotient_of_mem_ccCoset U F₁.1).subset fun _ h h0 ↦ h (by simp [h0]))
          ((finite_support_quotient_of_mem_ccCoset U F₂.1).subset fun _ h h0 ↦ h (by simp [h0]))
      map_smul' := fun c F ↦ by
        simp_rw [RingHom.id_apply, Submodule.coe_smul, SmoothCompactlySupported.smul_apply,
          smul_eq_mul, mul_smul]
        have hfin : (Function.support fun q : G ⧸ U.toSubgroup ↦
            F.1 q.out • V.obj.ρ q.out v).Finite :=
          (finite_support_quotient_of_mem_ccCoset U F.1).subset fun _ h h0 ↦ h (by simp [h0])
        exact ((LinearMap.lsmul k V.obj.V c).toAddMonoidHom.map_finsum hfin).symm }
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := toLin
      isIntertwining' := fun g ↦ LinearMap.ext fun F ↦ by
        have hfin : (Function.support fun q : G ⧸ U.toSubgroup ↦
            F.1 q.out • V.obj.ρ q.out v).Finite :=
          (finite_support_quotient_of_mem_ccCoset U F.1).subset fun _ h h0 ↦ h (by simp [h0])
        change (∑ᶠ q : G ⧸ U.toSubgroup, F.1 (g⁻¹ * q.out) • V.obj.ρ q.out v) =
          (V.obj.ρ g).toAddMonoidHom (∑ᶠ q : G ⧸ U.toSubgroup, F.1 q.out • V.obj.ρ q.out v)
        rw [(V.obj.ρ g).toAddMonoidHom.map_finsum hfin]
        have hperm : ∀ q : G ⧸ U.toSubgroup, F.1 (g⁻¹ * q.out) • V.obj.ρ q.out v =
            V.obj.ρ g (F.1 (g⁻¹ • q).out • V.obj.ρ (g⁻¹ • q).out v) := fun q ↦ by
          have hcoset : (g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out ∈ U := QuotientGroup.eq.mp <| by
            rw [QuotientGroup.out_eq']
            change (g⁻¹ • QuotientGroup.mk q.out : G ⧸ U.toSubgroup) = g⁻¹ • q
            rw [QuotientGroup.out_eq']
          have hFval : F.1 (g⁻¹ * q.out) = F.1 (g⁻¹ • q).out := by
            have := congrArg (fun φ : SmoothCompactlySupported G k ↦ φ (g⁻¹ * q.out)) (F.2 _ hcoset)
            simpa [rightRegularRep_apply, mul_assoc] using this.symm
          have hVval : V.obj.ρ q.out v = V.obj.ρ g (V.obj.ρ (g⁻¹ • q).out v) := by
            have hu : V.obj.ρ ((g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out)⁻¹ v = v := hv _ (U.inv_mem hcoset)
            calc V.obj.ρ q.out v
                = V.obj.ρ (g * ((g⁻¹ • q).out * ((g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out)⁻¹)) v := by
                  group
              _ = V.obj.ρ g (V.obj.ρ (g⁻¹ • q).out
                    (V.obj.ρ ((g⁻¹ * q.out)⁻¹ * (g⁻¹ • q).out)⁻¹ v)) := by simp [map_mul]
              _ = V.obj.ρ g (V.obj.ρ (g⁻¹ • q).out v) := by rw [hu]
          rw [hFval, hVval, map_smul]
        simp_rw [hperm]
        exact finsum_comp_equiv (MulAction.toPerm g⁻¹)
          (f := fun q : G ⧸ U.toSubgroup ↦ V.obj.ρ g (F.1 q.out • V.obj.ρ q.out v)) }

theorem frobeniusCosetMap_charFun (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (V : ModG k G) (v : V.obj.V) (hv : ∀ u ∈ U, V.obj.ρ u v = v) :
    (frobeniusCosetMap k G U V v hv).hom.hom
        ⟨charFunLeftCoset k 1 U hU, charFunLeftCoset_mem_ccCosetSubrep 1 U hU⟩ = v := by
  classical
  change (∑ᶠ q : G ⧸ U.toSubgroup, charFunLeftCoset k 1 U hU q.out • V.obj.ρ q.out v) = v
  let q₁ : G ⧸ U.toSubgroup := QuotientGroup.mk 1
  have hterm : ∀ q : G ⧸ U.toSubgroup,
      charFunLeftCoset k 1 U hU q.out • V.obj.ρ q.out v = if q = q₁ then v else 0 := fun q ↦ by
    rw [charFunLeftCoset_apply, inv_one, one_mul]
    split_ifs with hmem hq hq
    · subst hq; rw [one_smul]; exact hv _ hmem
    · exact False.elim <| hq <| (QuotientGroup.out_eq' q).symm.trans
        (QuotientGroup.eq.mpr (by simpa using U.inv_mem hmem))
    · subst hq; exact False.elim <| hmem <| by
        simpa [q₁] using QuotientGroup.eq.mp (QuotientGroup.out_eq' q₁).symm
    · rw [zero_smul]
  simp_rw [hterm]; rw [finsum_eq_single _ q₁ fun q hq ↦ by simp [hq]]; simp

/-- Frobenius reciprocity isomorphism `Hom_{Mod(G)}(C_c(G/U, k), V) ≃ₗ[k] V^U` for a compact
open subgroup `U ≤ G`. -/
noncomputable def frobeniusCosetEquiv (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (V : ModG k G) :
    (ccCosetObj k G U ⟶ V) ≃ₗ[k] Representation.invariants (V.obj.ρ.comp U.subtype) where
  toFun φ :=
    ⟨φ.hom.hom ⟨charFunLeftCoset k 1 U hU, charFunLeftCoset_mem_ccCosetSubrep 1 U hU⟩,
      (Representation.mem_invariants _ _).mpr fun u ↦ by
        have hinter := Rep.hom_comm_apply φ.hom (u : G)
          ⟨charFunLeftCoset k 1 U hU, charFunLeftCoset_mem_ccCosetSubrep 1 U hU⟩
        change V.obj.ρ (u : G) (φ.hom.hom _) = φ.hom.hom _
        rw [← hinter]; congr 1; apply Subtype.ext
        change leftRegularRep k G (u : G) (charFunLeftCoset k 1 U hU) = charFunLeftCoset k 1 U hU
        rw [leftRegularRep_charFunLeftCoset]
        classical
        ext y
        rw [charFunLeftCoset_apply, charFunLeftCoset_apply, mul_one, inv_one, one_mul]
        have heq : u.1⁻¹ * y ∈ U ↔ y ∈ U :=
          ⟨fun h ↦ by simpa using U.mul_mem u.2 h, fun h ↦ U.mul_mem (U.inv_mem u.2) h⟩
        simp only [heq]⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl
  invFun w := frobeniusCosetMap k G U V w.1 fun u hu ↦
    (Representation.mem_invariants _ _).mp w.2 ⟨u, hu⟩
  left_inv φ := by
    refine Rep.Smooth.hom_ext_apply fun F ↦ ?_
    obtain ⟨s, _, hs⟩ := exists_finset_sum_charFunLeftCoset U hU F.1 F.2
    let fchar : G → (ccCosetObj k G U).obj.V := fun x ↦
      ⟨charFunLeftCoset k x U hU, charFunLeftCoset_mem_ccCosetSubrep x U hU⟩
    have hF_eq : F = ∑ x ∈ s, F.1 x • fchar x := Subtype.ext <| by
      rw [ccCosetObj_coe_finset_sum_smul]; exact hs
    rw [hF_eq, map_sum, map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    have hfx : fchar x = (ccCosetObj k G U).obj.ρ x (fchar 1) := Subtype.ext <| by
      change charFunLeftCoset k x U hU = leftRegularRep k G x (charFunLeftCoset k 1 U hU)
      rw [leftRegularRep_charFunLeftCoset, mul_one]
    rw [hfx]
    have hinv : ∀ u ∈ U, V.obj.ρ u (φ.hom.hom (fchar 1)) = φ.hom.hom (fchar 1) := fun u hu ↦ by
      have hinter := Rep.hom_comm_apply φ.hom u (fchar 1)
      have hcu : (ccCosetObj k G U).obj.ρ u (fchar 1) = fchar 1 := Subtype.ext <| by
        classical
        change leftRegularRep k G u (charFunLeftCoset k 1 U hU) = charFunLeftCoset k 1 U hU
        rw [leftRegularRep_charFunLeftCoset, mul_one]; ext y
        rw [charFunLeftCoset_apply, charFunLeftCoset_apply, inv_one, one_mul]
        have heq : u⁻¹ * y ∈ U ↔ y ∈ U :=
          ⟨fun h ↦ by simpa using U.mul_mem hu h, fun h ↦ U.mul_mem (U.inv_mem hu) h⟩
        simp only [heq]
      exact hinter.symm.trans (congrArg φ.hom.hom hcu)
    let ψ := frobeniusCosetMap k G U V (φ.hom.hom (fchar 1)) hinv
    have h1 := Rep.hom_comm_apply ψ.hom x (fchar 1)
    have h2 := Rep.hom_comm_apply φ.hom x (fchar 1)
    change ψ.hom.hom (((ccCosetObj k G U).obj.ρ x) (fchar 1)) =
      V.obj.ρ x (ψ.hom.hom (fchar 1)) at h1
    change φ.hom.hom (((ccCosetObj k G U).obj.ρ x) (fchar 1)) = V.obj.ρ x (φ.hom.hom (fchar 1))
      at h2
    rw [h1, h2]
    congr 1
    exact frobeniusCosetMap_charFun k G U hU V (φ.hom.hom (fchar 1)) hinv
  right_inv w := Subtype.ext (frobeniusCosetMap_charFun k G U hU V w.1 _)

/-- Every vector in a smooth representation `V : ModG k G` is fixed by some compact open subgroup
`U ≤ G`, yielding a `G`-equivariant map `C_c(G/U, k) ⟶ V` hitting `v`. -/
theorem exists_compact_openSubgroup_frobenius (V : ModG k G) (v : V.obj.V) :
    ∃ (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (φ : ccCosetObj k G U ⟶ V),
      φ.hom.hom ⟨charFunLeftCoset k 1 U hU, charFunLeftCoset_mem_ccCosetSubrep 1 U hU⟩ = v := by
  obtain ⟨W, hW⟩ := Representation.isSmooth_iff.mp V.property v
  obtain ⟨U, hUc, hUW⟩ := exists_compact_openSubgroup_le W
  refine ⟨U, hUc, frobeniusCosetMap k G U V v fun u hu ↦ hW u (hUW hu),
    frobeniusCosetMap_charFun k G U hUc V v _⟩
end FrobeniusReciprocity
end CosetRepresentations


end Papers.arxiv_2105_06128
