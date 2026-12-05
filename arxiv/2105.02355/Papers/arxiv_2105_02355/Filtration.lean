module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2105_02355.Height
public import Papers.arxiv_2105_02355.Trace
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Homological Systems and $\Delta$-Filtered Modules

This module formalizes homological systems $(\Delta; \Omega, \le)$, the order-theoretic
vanishing properties of `Hom` and `Ext^1` (``), splitting of short exact
sequences with vanishing `Ext^1`, the category $\mathfrak{F}(\Delta)$ of $\Delta$-filtered modules
together with its closure under zero objects, isomorphisms, and extensions, and factor
multiplicities $\ell_\omega(F)$ under standard Lean axioms (`arXiv:2105.02355v1`).

## Main declarations

* `Papers.arxiv_2105_02355.IsHomologicalSystem`: predicate bundling the axioms of a finite
  homological system $(\Delta; \Omega, \le)$ in `FGModuleCat.{v} Λ`.
* `Papers.arxiv_2105_02355.IsHomologicalSystem.subsingleton_hom_of_height_gt`,
  `Papers.arxiv_2105_02355.IsHomologicalSystem.hom_eq_zero_of_height_gt`,
  `Papers.arxiv_2105_02355.IsHomologicalSystem.subsingleton_ext_of_height_ge`,
  `Papers.arxiv_2105_02355.IsHomologicalSystem.ext_eq_zero_of_height_ge`: vanishing of
  `Hom(Δ ω, Δ ω')` when $h(\omega') < h(\omega)$ and of `Ext^1(Δ ω, Δ ω')` when
  $h(\omega') \le h(\omega)$ (``).
* `Papers.arxiv_2105_02355.extAddEquivOfIso`,
  `Papers.arxiv_2105_02355.subsingleton_ext_of_iso`,
  `Papers.arxiv_2105_02355.exists_isCompl_of_subsingleton_ext`,
  `Papers.arxiv_2105_02355.exists_linearEquiv_prod_of_subsingleton_ext`: isomorphism invariance of
  `Ext^1` and splitting of short exact sequences with trivial `Ext^1`.
* `Papers.arxiv_2105_02355.DeltaFiltration`,
  `Papers.arxiv_2105_02355.IsDeltaFiltered`,
  `Papers.arxiv_2105_02355.deltaFilteredSubcategory`: $\Delta$-filtrations and the full
  subcategory $\mathfrak{F}(\Delta)$ of $\Delta$-filtered modules.
* `Papers.arxiv_2105_02355.DeltaFiltration.ofSubsingleton`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_subsingleton`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_isZero`,
  `Papers.arxiv_2105_02355.DeltaFiltration.congr`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_iso`,
  `Papers.arxiv_2105_02355.DeltaFiltration.smash`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_shortExact`: closure of $\mathfrak{F}(\Delta)$ under
  zero objects, isomorphisms, and short exact extensions.
* `Papers.arxiv_2105_02355.DeltaFiltration.factorIndex`,
  `Papers.arxiv_2105_02355.DeltaFiltration.subquotient_iso_factorIndex`,
  `Papers.arxiv_2105_02355.DeltaFiltration.factorIndex_eq_of_iso`,
  `Papers.arxiv_2105_02355.DeltaFiltration.multiplicity`,
  `Papers.arxiv_2105_02355.DeltaFiltration.sum_multiplicity_eq_length`,
  `Papers.arxiv_2105_02355.DeltaFiltration.multiplicity_smash`,
  `Papers.arxiv_2105_02355.DeltaFiltration.multiplicity_congr`: unique factor indices and
  multiplicities $\ell_\omega(F)$ of a $\Delta$-filtration.

## Source correspondence

* `main.tex`:
  - Homological systems (HS1--HS4): `IsHomologicalSystem`.
  - Observation ``: `IsHomologicalSystem.subsingleton_hom_of_height_gt`,
    `IsHomologicalSystem.hom_eq_zero_of_height_gt`,
    `IsHomologicalSystem.subsingleton_ext_of_height_ge`,
    `IsHomologicalSystem.ext_eq_zero_of_height_ge`.
  - $\Delta$-filtrations and closure of $\mathfrak{F}(\Delta)$: `DeltaFiltration`,
    `IsDeltaFiltered`, `deltaFilteredSubcategory`, `isDeltaFiltered_of_isZero`,
    `isDeltaFiltered_of_iso`, `DeltaFiltration.smash`, `isDeltaFiltered_of_shortExact`.
  - Factor multiplicities $\ell_\omega(F)$ and length sum: `DeltaFiltration.factorIndex`,
    `DeltaFiltration.multiplicity`, `DeltaFiltration.sum_multiplicity_eq_length`,
    `DeltaFiltration.multiplicity_smash`, `DeltaFiltration.multiplicity_congr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02355

open CategoryTheory

universe u v

attribute [local instance]
  CategoryTheory.Limits.HasBinaryBiproducts.of_hasBinaryCoproducts

/-! ### Homological systems and height-order vanishing -/

/-- A homological system $(\Delta; \Omega, \le)$ in `FGModuleCat.{v} Λ` consists of a finite
nonempty preordered index set $(\Omega, \le)$ and a family $\Delta = \{\Delta_\omega\}_{\omega \in
\Omega}$ of pairwise non-isomorphic indecomposable modules such that nonzero homomorphisms and
first extensions respect the preorder and strict preorder respectively. -/
class IsHomologicalSystem {Λ : Type u} [Ring Λ] [Small.{v} Λ] (Ω : Type*)
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] (Δ : Ω → FGModuleCat.{v} Λ) : Prop where
  /-- Each standard module $\Delta_\omega$ is indecomposable in `FGModuleCat.{v} Λ`. -/
  indecomposable : ∀ ω : Ω, Indecomposable (Δ ω)
  /-- Distinct indices $\omega \ne \omega'$ give non-isomorphic modules $\Delta_\omega \not\cong
  \Delta_{\omega'}$. -/
  pairwise_noniso : ∀ {ω ω' : Ω}, ω ≠ ω' → IsEmpty (Δ ω ≅ Δ ω')
  /-- Nonzero homomorphisms $\Delta_\omega \to \Delta_{\omega'}$ imply $\omega \le \omega'$. -/
  hom_le : ∀ {ω ω' : Ω}, Nontrivial (Δ ω ⟶ Δ ω') → ω ≤ ω'
  /-- Nonzero first extensions $\mathrm{Ext}^1_\Lambda(\Delta_\omega, \Delta_{\omega'})$ imply
  $\omega \le \omega'$ and $\omega' \not\le \omega$. -/
  ext_lt : ∀ {ω ω' : Ω},
    Nontrivial (CategoryTheory.Abelian.Ext.{v} (Δ ω).obj (Δ ω').obj 1) →
      ω ≤ ω' ∧ ¬ (ω' ≤ ω)

private theorem nontrivial_of_indecomposable {Λ : Type u} [Ring Λ] {X : FGModuleCat.{v} Λ}
    (hX : Indecomposable X) : Nontrivial X := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  exact hX.1 ((CategoryTheory.Limits.IsZero.iff_id_eq_zero X).mpr
    (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))

/-- In a homological system, if $h(\omega') < h(\omega)$, then
$\mathrm{Hom}_\Lambda(\Delta_\omega, \Delta_{\omega'})$ is a subsingleton. -/
theorem IsHomologicalSystem.subsingleton_hom_of_height_gt
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {ω ω' : Ω}
    (h : preorderHeight ω' < preorderHeight ω) :
    Subsingleton (Δ ω ⟶ Δ ω') := by
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  exact not_le_of_preorderHeight_lt h (IsHomologicalSystem.hom_le hnt)

/-- In a homological system, if $h(\omega') < h(\omega)$, then every morphism
$\Delta_\omega \to \Delta_{\omega'}$ is zero. -/
theorem IsHomologicalSystem.hom_eq_zero_of_height_gt
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {ω ω' : Ω}
    (h : preorderHeight ω' < preorderHeight ω) (f : Δ ω ⟶ Δ ω') :
    f = 0 :=
  @Subsingleton.elim _ (IsHomologicalSystem.subsingleton_hom_of_height_gt h) f 0

/-- In a homological system, if $h(\omega') \le h(\omega)$, then
$\mathrm{Ext}^1_\Lambda(\Delta_\omega, \Delta_{\omega'})$ is a subsingleton. -/
theorem IsHomologicalSystem.subsingleton_ext_of_height_ge
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {ω ω' : Ω}
    (h : preorderHeight ω' ≤ preorderHeight ω) :
    Subsingleton (CategoryTheory.Abelian.Ext.{v} (Δ ω).obj (Δ ω').obj 1) := by
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  obtain ⟨hle, hnle⟩ := IsHomologicalSystem.ext_lt hnt
  exact absurd (preorderHeight_lt_of_le_of_not_le hle hnle) (not_lt_of_ge h)

/-- In a homological system, if $h(\omega') \le h(\omega)$, then every element of
$\mathrm{Ext}^1_\Lambda(\Delta_\omega, \Delta_{\omega'})$ is zero. -/
theorem IsHomologicalSystem.ext_eq_zero_of_height_ge
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {ω ω' : Ω}
    (h : preorderHeight ω' ≤ preorderHeight ω)
    (e : CategoryTheory.Abelian.Ext.{v} (Δ ω).obj (Δ ω').obj 1) :
    e = 0 :=
  @Subsingleton.elim _ (IsHomologicalSystem.subsingleton_ext_of_height_ge h) e 0

/-- Every module $\Delta_\omega$ in a homological system is nontrivial. -/
theorem IsHomologicalSystem.nontrivial
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] (ω : Ω) :
    Nontrivial (Δ ω) :=
  nontrivial_of_indecomposable (IsHomologicalSystem.indecomposable ω)

/-- In a homological system, if $h(\omega') < h(\omega)$, then the space of $\Lambda$-linear maps
$\Delta_\omega \to_\Lambda \Delta_{\omega'}$ is a subsingleton. -/
theorem IsHomologicalSystem.subsingleton_linearMap_of_height_gt
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {ω ω' : Ω}
    (h : preorderHeight ω' < preorderHeight ω) :
    Subsingleton (Δ ω →ₗ[Λ] Δ ω') :=
  ⟨fun f g => congrArg (fun φ : Δ ω ⟶ Δ ω' => φ.hom.hom)
    (@Subsingleton.elim _ (IsHomologicalSystem.subsingleton_hom_of_height_gt h)
      (FGModuleCat.ofHom f) (FGModuleCat.ofHom g))⟩

/-! ### `Ext^1` transport and splitting of short exact sequences -/

/-- Isomorphisms $X \cong X'$ and $Y \cong Y'$ in `ModuleCat.{v} Λ` induce an additive equivalence
between $\mathrm{Ext}^1_\Lambda(X, Y)$ and $\mathrm{Ext}^1_\Lambda(X', Y')$. -/
noncomputable def extAddEquivOfIso {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {X X' Y Y' : ModuleCat.{v} Λ} (e : X ≅ X') (f : Y ≅ Y') :
    CategoryTheory.Abelian.Ext.{v} X Y 1 ≃+ CategoryTheory.Abelian.Ext.{v} X' Y' 1 where
  toFun x := (CategoryTheory.Abelian.Ext.mk₀ e.inv).comp
    (x.comp (CategoryTheory.Abelian.Ext.mk₀ f.hom) (add_zero 1)) (zero_add 1)
  invFun y := (CategoryTheory.Abelian.Ext.mk₀ e.hom).comp
    (y.comp (CategoryTheory.Abelian.Ext.mk₀ f.inv) (add_zero 1)) (zero_add 1)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp

/-- Vanishing of $\mathrm{Ext}^1_\Lambda$ transports across isomorphisms in both arguments. -/
theorem subsingleton_ext_of_iso {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {X X' Y Y' : ModuleCat.{v} Λ} (e : X ≅ X') (f : Y ≅ Y')
    (h : Subsingleton (CategoryTheory.Abelian.Ext.{v} X Y 1)) :
    Subsingleton (CategoryTheory.Abelian.Ext.{v} X' Y' 1) :=
  ⟨fun _ _ => (extAddEquivOfIso e f).symm.injective (Subsingleton.elim _ _)⟩

/-- A short exact sequence $0 \to K \xrightarrow{f} E \xrightarrow{g} Q \to 0$ with
$\mathrm{Ext}^1_\Lambda(Q, K) = 0$ splits: there is a submodule $\overline{N} \le E$ complementary
to $\mathrm{im}(f)$ with $\overline{N} \simeq_\Lambda Q$ and $E \⧸ \overline{N} \simeq_\Lambda K$.
-/
theorem exists_isCompl_of_subsingleton_ext {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {K E Q : Type v} [AddCommGroup K] [Module Λ K]
    [AddCommGroup E] [Module Λ E] [AddCommGroup Q] [Module Λ Q]
    (f : K →ₗ[Λ] E) (g : E →ₗ[Λ] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hExt : Subsingleton
      (CategoryTheory.Abelian.Ext.{v} (ModuleCat.of Λ Q) (ModuleCat.of Λ K) 1)) :
    ∃ Nbar : Submodule Λ E,
      IsCompl (LinearMap.range f) Nbar ∧
        Nonempty (Nbar ≃ₗ[Λ] Q) ∧
        Nonempty ((E ⧸ Nbar) ≃ₗ[Λ] K) := by
  let S : ShortComplex (ModuleCat.{v} Λ) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext hex.linearMap_comp_eq_zero)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
  obtain ⟨rCat, hrCat⟩ := hS.exists_f_comp_eq_of_ext_eq_zero
    (Y := ModuleCat.of Λ K) (fun x => Subsingleton.elim x 0) (𝟙 (ModuleCat.of Λ K))
  let r : E →ₗ[Λ] K := rCat.hom
  have hr : ∀ x : K, r (f x) = x := fun x =>
    congrArg (fun φ : S.X₁ ⟶ ModuleCat.of Λ K => ModuleCat.Hom.hom φ x) hrCat
  have hinj : Function.Injective (g.domRestrict (LinearMap.ker r)) := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hyy'
    have hgy : g y = g y' := hyy'
    have hker : y - y' ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, hgy, sub_self]
    obtain ⟨x, hx⟩ := (hex (y - y')).mp hker
    have hry : r (y - y') = 0 := by
      rw [map_sub, LinearMap.mem_ker.mp hy, LinearMap.mem_ker.mp hy', sub_self]
    have hx0 : x = 0 := by rw [← hr x, hx, hry]
    ext
    rw [← sub_eq_zero, ← hx, hx0, map_zero]
  have hsurj : Function.Surjective (g.domRestrict (LinearMap.ker r)) := by
    intro q
    obtain ⟨e, rfl⟩ := hg q
    have hgfe : g (f (r e)) = 0 := (hex (f (r e))).mpr ⟨r e, rfl⟩
    refine ⟨⟨e - f (r e), by simp [LinearMap.mem_ker, hr]⟩, ?_⟩
    change g (e - f (r e)) = g e
    rw [map_sub, hgfe, sub_zero]
  refine ⟨LinearMap.ker r, ?_,
    Nonempty.intro (LinearEquiv.ofBijective (g.domRestrict (LinearMap.ker r))
      (And.intro hinj hsurj)),
    Nonempty.intro (LinearMap.quotKerEquivOfSurjective r fun x => Exists.intro (f x) (hr x))⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨?_, ?_⟩
  · rintro y ⟨⟨x, rfl⟩, hy⟩
    have hx : x = 0 := by simpa [r, hr x] using hy
    simp [hx]
  · intro e _
    have hsub : e - f (r e) ∈ LinearMap.ker r := by
      simp [LinearMap.mem_ker, hr]
    simpa using Submodule.add_mem_sup (LinearMap.mem_range_self f (r e)) hsub

/-- A short exact sequence $0 \to K \xrightarrow{f} E \xrightarrow{g} Q \to 0$ with
$\mathrm{Ext}^1_\Lambda(Q, K) = 0$ induces a linear equivalence $E \simeq_\Lambda K \times Q$. -/
theorem exists_linearEquiv_prod_of_subsingleton_ext {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {K E Q : Type v} [AddCommGroup K] [Module Λ K]
    [AddCommGroup E] [Module Λ E] [AddCommGroup Q] [Module Λ Q]
    (f : K →ₗ[Λ] E) (g : E →ₗ[Λ] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hExt : Subsingleton
      (CategoryTheory.Abelian.Ext.{v} (ModuleCat.of Λ Q) (ModuleCat.of Λ K) 1)) :
    Nonempty (E ≃ₗ[Λ] K × Q) := by
  obtain ⟨Nbar, hcompl, ⟨eQ⟩, _⟩ :=
    exists_isCompl_of_subsingleton_ext f g hf hg hex hExt
  exact ⟨(Submodule.prodEquivOfIsCompl (LinearMap.range f) Nbar hcompl).symm.trans
    ((LinearEquiv.ofInjective f hf).symm.prodCongr eQ)⟩

/-! ### $\Delta$-filtrations and closure properties of $\mathfrak{F}(\Delta)$ -/

/-- A finite $\Delta$-filtration $\{0\} = M_0 \subsetneq M_1 \subsetneq \cdots \subsetneq M_t = M$
of a finitely generated $\Lambda$-module $M$, whose successive subquotients $M_{i+1} \⧸ M_i$ are
isomorphic to modules in the family $\Delta$. -/
@[ext]
structure DeltaFiltration {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) where
  /-- The number $t$ of successive factors in the $\Delta$-filtration. -/
  length : ℕ
  /-- The ascending chain of submodules $M_0, M_1, \dots, M_t \le M$. -/
  step : Fin (length + 1) → Submodule Λ M
  /-- The initial submodule $M_0$ is the zero submodule $\bot$. -/
  step_zero : step 0 = ⊥
  /-- The terminal submodule $M_t$ is the whole module $\top$. -/
  step_last : step ⟨length, Nat.lt_succ_self _⟩ = ⊤
  /-- Strict containment $M_i \subsetneq M_j$ whenever $i < j$. -/
  strictMono : StrictMono step
  /-- Each successive subquotient $M_{i+1} \⧸ M_i$ is $\Lambda$-linearly isomorphic to
  $\Delta_\omega$ for some $\omega \in \Omega$. -/
  quot_iso : ∀ i : Fin length, ∃ ω : Ω,
    Nonempty ((↥(step i.succ) ⧸ (step i.castSucc).comap (step i.succ).subtype) ≃ₗ[Λ] Δ ω)

/-- The $i$-th successive subquotient $M_{i+1} \⧸ M_i$ of a $\Delta$-filtration `F`. -/
abbrev DeltaFiltration.subquotient {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (i : Fin F.length) : Type v :=
  ↥(F.step i.succ) ⧸ (F.step i.castSucc).comap (F.step i.succ).subtype

/-- Unfolding identity for `DeltaFiltration.subquotient`. -/
theorem DeltaFiltration.subquotient_def {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (i : Fin F.length) :
    F.subquotient i =
      (↥(F.step i.succ) ⧸ (F.step i.castSucc).comap (F.step i.succ).subtype) :=
  rfl

/-- The step map of a $\Delta$-filtration is monotone. -/
theorem DeltaFiltration.step_mono {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) : Monotone F.step :=
  F.strictMono.monotone

/-- Each step of a $\Delta$-filtration is strictly contained in the next step. -/
theorem DeltaFiltration.step_lt_succ {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (i : Fin F.length) :
    F.step i.castSucc < F.step i.succ :=
  F.strictMono Fin.castSucc_lt_succ

/-- Each step of a $\Delta$-filtration is contained in the next step. -/
theorem DeltaFiltration.step_le_succ {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (i : Fin F.length) :
    F.step i.castSucc ≤ F.step i.succ :=
  (F.step_lt_succ i).le

/-- A finitely generated module $M$ is $\Delta$-filtered if it admits a $\Delta$-filtration. -/
def IsDeltaFiltered {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) : Prop :=
  Nonempty (DeltaFiltration Δ M)

/-- Definitional unfolding of `IsDeltaFiltered`. -/
theorem isDeltaFiltered_def {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) :
    IsDeltaFiltered Δ M ↔ Nonempty (DeltaFiltration Δ M) :=
  Iff.rfl

/-- The full subcategory $\mathfrak{F}(\Delta)$ of $\Delta$-filtered modules in `FGModuleCat.{v} Λ`.
-/
def deltaFilteredSubcategory {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) : ObjectProperty (FGModuleCat.{v} Λ) :=
  fun M => IsDeltaFiltered Δ M

/-- Membership in `deltaFilteredSubcategory Δ` is `IsDeltaFiltered Δ`. -/
@[simp]
theorem deltaFilteredSubcategory_apply {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) :
    deltaFilteredSubcategory Δ M ↔ IsDeltaFiltered Δ M :=
  Iff.rfl

/-- The trivial $\Delta$-filtration of length $0$ on a subsingleton module. -/
def DeltaFiltration.ofSubsingleton {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) [Subsingleton M] :
    DeltaFiltration Δ M where
  length := 0
  step := fun _ => ⊥
  step_zero := rfl
  step_last := Submodule.ext fun x => by simp [Subsingleton.elim x 0]
  strictMono := fun _ _ hij => absurd hij (by omega)
  quot_iso := fun i => Fin.elim0 i

/-- Every subsingleton module is $\Delta$-filtered. -/
theorem isDeltaFiltered_of_subsingleton {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) [Subsingleton M] :
    IsDeltaFiltered Δ M :=
  ⟨DeltaFiltration.ofSubsingleton Δ M⟩

/-- Every zero object in `FGModuleCat.{v} Λ` is $\Delta$-filtered. -/
theorem isDeltaFiltered_of_isZero {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) {M : FGModuleCat.{v} Λ}
    (hM : Limits.IsZero M) :
    IsDeltaFiltered Δ M := by
  have hid : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src (𝟙 M) 0
  have : Subsingleton (M : Type v) := subsingleton_of_forall_eq (0 : M) fun x =>
    congrArg (fun φ : M ⟶ M => φ.hom.hom x) hid
  exact isDeltaFiltered_of_subsingleton Δ M

/-- Transport of a $\Delta$-filtration along a $\Lambda$-linear equivalence
$M \simeq_\Lambda M'$. -/
noncomputable def DeltaFiltration.congr {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M M' : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (e : M ≃ₗ[Λ] M') :
    DeltaFiltration Δ M' where
  length := F.length
  step := fun i => (F.step i).map (e : M →ₗ[Λ] M')
  step_zero := by simp [F.step_zero]
  step_last := by
    rw [F.step_last, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  strictMono := (Submodule.orderIsoMapComap e).strictMono.comp F.strictMono
  quot_iso := fun i => by
    obtain ⟨ω, ⟨iso⟩⟩ := F.quot_iso i
    exact ⟨ω, ⟨(LinearMap.mapSubquotientEquivOfInjective (e : M →ₗ[Λ] M') e.injective
      (F.step i.castSucc) (F.step i.succ)).trans iso⟩⟩

/-- The property of being $\Delta$-filtered is closed under isomorphisms in `FGModuleCat.{v} Λ`. -/
theorem isDeltaFiltered_of_iso {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M M' : FGModuleCat.{v} Λ}
    (e : M ≅ M') (hM : IsDeltaFiltered Δ M) :
    IsDeltaFiltered Δ M' := by
  obtain ⟨F⟩ := hM
  exact ⟨F.congr (FGModuleCat.isoToLinearEquiv e)⟩

/-- The full subcategory $\mathfrak{F}(\Delta)$ contains zero objects. -/
instance instContainsZeroDeltaFilteredSubcategory {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) :
    (deltaFilteredSubcategory Δ).ContainsZero where
  exists_zero :=
    ⟨FGModuleCat.of Λ PUnit,
      (Limits.IsZero.iff_id_eq_zero _).mpr
        (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)),
      isDeltaFiltered_of_subsingleton Δ _⟩

/-- The full subcategory $\mathfrak{F}(\Delta)$ is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsDeltaFilteredSubcategory {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) :
    (deltaFilteredSubcategory Δ).IsClosedUnderIsomorphisms where
  of_iso e hM := isDeltaFiltered_of_iso e hM

private def smashStep {Λ : Type u} [Ring Λ] {L M N : Type v}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N]
    {t₁ t₂ : ℕ} (s₁ : Fin (t₁ + 1) → Submodule Λ L) (s₂ : Fin (t₂ + 1) → Submodule Λ N)
    (f : L →ₗ[Λ] M) (g : M →ₗ[Λ] N) (k : Fin (t₁ + t₂ + 1)) : Submodule Λ M :=
  if h : k.val ≤ t₁ then
    (s₁ ⟨k.val, Nat.lt_succ_of_le h⟩).map f
  else
    (s₂ ⟨k.val - t₁, by omega⟩).comap g

private theorem smashStep_of_le {Λ : Type u} [Ring Λ] {L M N : Type v}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N]
    {t₁ t₂ : ℕ} (s₁ : Fin (t₁ + 1) → Submodule Λ L) (s₂ : Fin (t₂ + 1) → Submodule Λ N)
    (f : L →ₗ[Λ] M) (g : M →ₗ[Λ] N) {k : Fin (t₁ + t₂ + 1)} (h : k.val ≤ t₁) :
    smashStep s₁ s₂ f g k = (s₁ ⟨k.val, Nat.lt_succ_of_le h⟩).map f :=
  dite_eq_left h

private theorem smashStep_of_ge {Λ : Type u} [Ring Λ] {L M N : Type v}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N]
    {t₁ t₂ : ℕ} {s₁ : Fin (t₁ + 1) → Submodule Λ L} {s₂ : Fin (t₂ + 1) → Submodule Λ N}
    (hs₁_top : s₁ ⟨t₁, Nat.lt_succ_self _⟩ = ⊤) (hs₂_bot : s₂ 0 = ⊥)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N} (hfg : LinearMap.range f = LinearMap.ker g)
    {k : Fin (t₁ + t₂ + 1)} (h : t₁ ≤ k.val) :
    smashStep s₁ s₂ f g k = (s₂ ⟨k.val - t₁, by omega⟩).comap g := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [smashStep_of_le s₁ s₂ f g (le_of_eq heq.symm)]
    have hidx₁ : (⟨k.val, Nat.lt_succ_of_le (le_of_eq heq.symm)⟩ : Fin (t₁ + 1)) =
        ⟨t₁, Nat.lt_succ_self _⟩ := Fin.ext heq.symm
    have hidx₂ : (⟨k.val - t₁, by omega⟩ : Fin (t₂ + 1)) = 0 := Fin.ext (by simp [heq])
    rw [hidx₁, hidx₂, hs₁_top, hs₂_bot, Submodule.map_top, Submodule.comap_bot, hfg]
  · exact dite_eq_right (not_le_of_gt hlt)

private theorem smashStep_mono {Λ : Type u} [Ring Λ] {L M N : Type v}
    [AddCommGroup L] [Module Λ L] [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N]
    {t₁ t₂ : ℕ} {s₁ : Fin (t₁ + 1) → Submodule Λ L} {s₂ : Fin (t₂ + 1) → Submodule Λ N}
    (hs₁_mono : Monotone s₁) (hs₂_mono : Monotone s₂)
    (hs₁_top : s₁ ⟨t₁, Nat.lt_succ_self _⟩ = ⊤) (hs₂_bot : s₂ 0 = ⊥)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N} (hfg : LinearMap.range f = LinearMap.ker g) :
    Monotone (smashStep s₁ s₂ f g) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  by_cases hb : b.val ≤ t₁
  · have ha : a.val ≤ t₁ := hab'.trans hb
    rw [smashStep_of_le s₁ s₂ f g ha, smashStep_of_le s₁ s₂ f g hb]
    exact Submodule.map_mono (hs₁_mono hab')
  · by_cases ha : t₁ ≤ a.val
    · have hb' : t₁ ≤ b.val := ha.trans hab'
      rw [smashStep_of_ge hs₁_top hs₂_bot hfg ha, smashStep_of_ge hs₁_top hs₂_bot hfg hb']
      exact Submodule.comap_mono (hs₂_mono (Fin.mk_le_mk.mpr (by omega)))
    · have ha' : a.val ≤ t₁ := le_of_not_ge ha
      have hb' : t₁ ≤ b.val := le_of_not_ge hb
      let m : Fin (t₁ + t₂ + 1) := ⟨t₁, by omega⟩
      have hm_le : m.val ≤ t₁ := le_rfl
      have hm_ge : t₁ ≤ m.val := le_rfl
      have h1 : smashStep s₁ s₂ f g a ≤ smashStep s₁ s₂ f g m := by
        rw [smashStep_of_le s₁ s₂ f g ha', smashStep_of_le s₁ s₂ f g hm_le]
        exact Submodule.map_mono (hs₁_mono ha')
      have h2 : smashStep s₁ s₂ f g m ≤ smashStep s₁ s₂ f g b := by
        rw [smashStep_of_ge hs₁_top hs₂_bot hfg hm_ge, smashStep_of_ge hs₁_top hs₂_bot hfg hb']
        exact Submodule.comap_mono (hs₂_mono (Fin.mk_le_mk.mpr (by simp [m])))
      exact h1.trans h2

private noncomputable def smashSubquotientEquivLeft {Λ : Type u} [Ring Λ]
    {Ω : Type*} {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L) (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N} (hf : Function.Injective f)
    {i : Fin (F_L.length + F_N.length)} (hi : i.val < F_L.length) :
    (↥(smashStep F_L.step F_N.step f g i.succ) ⧸
      (smashStep F_L.step F_N.step f g i.castSucc).comap
        (smashStep F_L.step F_N.step f g i.succ).subtype) ≃ₗ[Λ]
      F_L.subquotient ⟨i.val, hi⟩ :=
  (Submodule.subquotientEquivOfEq _ _ _ _
    (smashStep_of_le F_L.step F_N.step f g (k := i.castSucc) (le_of_lt hi))
    (smashStep_of_le F_L.step F_N.step f g (k := i.succ) hi)).trans
    (LinearMap.mapSubquotientEquivOfInjective f hf
      (F_L.step (⟨i.val, hi⟩ : Fin F_L.length).castSucc)
      (F_L.step (⟨i.val, hi⟩ : Fin F_L.length).succ))

private noncomputable def smashSubquotientEquivRight {Λ : Type u} [Ring Λ]
    {Ω : Type*} {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L) (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    {i : Fin (F_L.length + F_N.length)} (hi : F_L.length ≤ i.val) :
    (↥(smashStep F_L.step F_N.step f g i.succ) ⧸
      (smashStep F_L.step F_N.step f g i.castSucc).comap
        (smashStep F_L.step F_N.step f g i.succ).subtype) ≃ₗ[Λ]
      F_N.subquotient ⟨i.val - F_L.length, by omega⟩ :=
  let j : Fin F_N.length := ⟨i.val - F_L.length, by omega⟩
  have hj1 : (⟨i.castSucc.val - F_L.length, by omega⟩ : Fin (F_N.length + 1)) = j.castSucc :=
    Fin.ext rfl
  have hj2 : (⟨i.succ.val - F_L.length, by omega⟩ : Fin (F_N.length + 1)) = j.succ :=
    Fin.ext (by simp [j]; omega)
  (Submodule.subquotientEquivOfEq _ _ _ _
    (smashStep_of_ge F_L.step_last F_N.step_zero hfg hi)
    (smashStep_of_ge F_L.step_last F_N.step_zero hfg (Nat.le_trans hi (Nat.le_succ i.val)))).trans
    ((Submodule.subquotientEquivOfEq _ _ _ _ (by rw [hj1]) (by rw [hj2])).trans
      (LinearMap.comapSubquotientEquivOfSurjective g hg (F_N.step j.castSucc) (F_N.step j.succ)))

private theorem strictMono_of_monotone_of_subquotient_nontrivial {Λ : Type u} [Ring Λ]
    {M : Type v} [AddCommGroup M] [Module Λ M] {t : ℕ}
    {s : Fin (t + 1) → Submodule Λ M} (hmono : Monotone s)
    (hnt : ∀ i : Fin t,
      Nontrivial (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype)) :
    StrictMono s := by
  have hsucc : ∀ i : Fin t, s i.castSucc < s i.succ := by
    intro i
    refine lt_of_le_of_ne (hmono (Fin.castSucc_le_succ i)) fun heq => ?_
    have hcomap : (s i.castSucc).comap (s i.succ).subtype = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ -
      change x ∈ s i.castSucc
      rw [heq]
      exact hx
    have hsub : Subsingleton (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr hcomap
    exact false_of_nontrivial_of_subsingleton
      (↥(s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype)
  intro a b hab
  have hab' : a.val < b.val := hab
  have ha : a.val < t := by omega
  let i : Fin t := ⟨a.val, ha⟩
  have hai : a = i.castSucc := Fin.ext rfl
  have hib : i.succ ≤ b := Fin.mk_le_mk.mpr (by omega)
  rw [hai]
  exact (hsucc i).trans_le (hmono hib)

end Papers.arxiv_2105_02355
end

public section

namespace Papers.arxiv_2105_02355

open CategoryTheory

universe u v

attribute [local instance]
  CategoryTheory.Limits.HasBinaryBiproducts.of_hasBinaryCoproducts

/-- Gluing a $\Delta$-filtration of $L$ and a $\Delta$-filtration of $N$ along a short exact
sequence $0 \to L \xrightarrow{f} M \xrightarrow{g} N \to 0$ yields a $\Delta$-filtration of $M$
of length $\ell(F_L) + \ell(F_N)$. -/
noncomputable def DeltaFiltration.smash {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L)
    (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    DeltaFiltration Δ M :=
  have hfg : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hex).symm
  have hmono : Monotone (smashStep F_L.step F_N.step f g) :=
    smashStep_mono F_L.step_mono F_N.step_mono F_L.step_last F_N.step_zero hfg
  have hquot : ∀ i : Fin (F_L.length + F_N.length), ∃ ω : Ω,
      Nonempty ((↥(smashStep F_L.step F_N.step f g i.succ) ⧸
        (smashStep F_L.step F_N.step f g i.castSucc).comap
          (smashStep F_L.step F_N.step f g i.succ).subtype) ≃ₗ[Λ] Δ ω) := by
    intro i
    by_cases hi : i.val < F_L.length
    · obtain ⟨ω, ⟨iso⟩⟩ := F_L.quot_iso ⟨i.val, hi⟩
      exact ⟨ω, ⟨(smashSubquotientEquivLeft F_L F_N hf hi).trans iso⟩⟩
    · have hi' : F_L.length ≤ i.val := le_of_not_gt hi
      obtain ⟨ω, ⟨iso⟩⟩ := F_N.quot_iso ⟨i.val - F_L.length, by omega⟩
      exact ⟨ω, ⟨(smashSubquotientEquivRight F_L F_N hg hfg hi').trans iso⟩⟩
  have hstrict : StrictMono (smashStep F_L.step F_N.step f g) := by
    refine strictMono_of_monotone_of_subquotient_nontrivial hmono fun i => ?_
    obtain ⟨ω, ⟨iso⟩⟩ := hquot i
    exact @Equiv.nontrivial _ _ iso.toEquiv (nontrivial_of_indecomposable (hInd ω))
  { length := F_L.length + F_N.length
    step := smashStep F_L.step F_N.step f g
    step_zero := by
      rw [smashStep_of_le F_L.step F_N.step f g (Nat.zero_le _)]
      have h0 : (⟨(0 : Fin (F_L.length + F_N.length + 1)).val,
          Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (F_L.length + 1)) = 0 := Fin.ext rfl
      rw [h0, F_L.step_zero, Submodule.map_bot]
    step_last := by
      rw [smashStep_of_ge F_L.step_last F_N.step_zero hfg (Nat.le_add_right _ _)]
      have hlast : (⟨F_L.length + F_N.length - F_L.length, by omega⟩ :
          Fin (F_N.length + 1)) = ⟨F_N.length, Nat.lt_succ_self _⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hlast, F_N.step_last, Submodule.comap_top]
    strictMono := hstrict
    quot_iso := hquot }

/-- The length of a glued $\Delta$-filtration is the sum of the lengths of its two pieces. -/
@[simp]
theorem DeltaFiltration.smash_length {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L)
    (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (F_L.smash hInd F_N hf hg hex).length = F_L.length + F_N.length :=
  (rfl)

end Papers.arxiv_2105_02355
end

@[expose] public section

namespace Papers.arxiv_2105_02355

open CategoryTheory

universe u v

attribute [local instance]
  CategoryTheory.Limits.HasBinaryBiproducts.of_hasBinaryCoproducts

/-- The category $\mathfrak{F}(\Delta)$ of $\Delta$-filtered modules is closed under extensions. -/
theorem isDeltaFiltered_of_shortExact {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ}
    (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    {L M N : FGModuleCat.{v} Λ}
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hL : IsDeltaFiltered Δ L) (hN : IsDeltaFiltered Δ N) :
    IsDeltaFiltered Δ M := by
  obtain ⟨F_L⟩ := hL
  obtain ⟨F_N⟩ := hN
  exact ⟨F_L.smash hInd F_N hf hg hex⟩

/-! ### Factor indices and multiplicities -/

/-- A choice of index $\omega \in \Omega$ such that the $i$-th subquotient of `F` is isomorphic to
$\Delta_\omega$. When $(\Delta; \Omega, \le)$ is a homological system, this index is unique. -/
noncomputable def DeltaFiltration.factorIndex {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (i : Fin F.length) : Ω :=
  (F.quot_iso i).choose

/-- The $i$-th subquotient of `F` is isomorphic to $\Delta_{\mathrm{factorIndex}(F, i)}$. -/
theorem DeltaFiltration.subquotient_iso_factorIndex {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (i : Fin F.length) :
    Nonempty (F.subquotient i ≃ₗ[Λ] Δ (F.factorIndex i)) :=
  (F.quot_iso i).choose_spec

/-- In a homological system, if the $i$-th subquotient of `F` is isomorphic to $\Delta_\omega$, then
`F.factorIndex i = ω`. -/
theorem DeltaFiltration.factorIndex_eq_of_iso {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) {i : Fin F.length} {ω : Ω}
    (h : Nonempty (F.subquotient i ≃ₗ[Λ] Δ ω)) :
    F.factorIndex i = ω := by
  by_contra hne
  obtain ⟨e₁⟩ := F.subquotient_iso_factorIndex i
  obtain ⟨e₂⟩ := h
  let e := e₁.symm.trans e₂
  let iso : Δ (F.factorIndex i) ≅ Δ ω :=
    { hom := FGModuleCat.ofHom e.toLinearMap
      inv := FGModuleCat.ofHom e.symm.toLinearMap
      hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)
      inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun x => e.apply_symm_apply x) }
  exact (IsHomologicalSystem.pairwise_noniso hne).false iso

/-- The multiplicity $\ell_\omega(F)$ of $\Delta_\omega$ as a successive subquotient of `F`. -/
noncomputable def DeltaFiltration.multiplicity {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (ω : Ω) : ℕ :=
  Nat.card { i : Fin F.length // Nonempty (F.subquotient i ≃ₗ[Λ] Δ ω) }

/-- Definitional unfolding of `DeltaFiltration.multiplicity`. -/
theorem DeltaFiltration.multiplicity_def {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (ω : Ω) :
    F.multiplicity ω =
      Nat.card { i : Fin F.length // Nonempty (F.subquotient i ≃ₗ[Λ] Δ ω) } :=
  rfl

/-- In a homological system, the sum of the multiplicities $\ell_\omega(F)$ over $\omega \in \Omega$
equals the length $\ell(F)$ of the filtration. -/
theorem DeltaFiltration.sum_multiplicity_eq_length {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω] {Δ : Ω → FGModuleCat.{v} Λ}
    [IsHomologicalSystem Ω Δ] {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) :
    ∑ ω : Ω, F.multiplicity ω = F.length := by
  classical
  have hterm : ∀ ω : Ω,
      F.multiplicity ω = Fintype.card { i : Fin F.length // F.factorIndex i = ω } := by
    intro ω
    rw [DeltaFiltration.multiplicity_def, Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨F.factorIndex_eq_of_iso, fun h => h ▸ F.subquotient_iso_factorIndex i⟩),
      Nat.card_eq_fintype_card]
  simp_rw [hterm, ← Fintype.card_sigma]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv F.factorIndex), Fintype.card_fin]

private noncomputable def subquotientCongrIndex {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) {i j : Fin F.length} (h : i = j) :
    F.subquotient i ≃ₗ[Λ] F.subquotient j := by
  subst h
  exact LinearEquiv.refl Λ _

/-- Gluing two $\Delta$-filtrations along a short exact sequence adds their multiplicities. -/
theorem DeltaFiltration.multiplicity_smash {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L)
    (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (ω : Ω) :
    (F_L.smash hInd F_N hf hg hex).multiplicity ω =
      F_L.multiplicity ω + F_N.multiplicity ω := by
  have hfg : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hex).symm
  let F := F_L.smash hInd F_N hf hg hex
  have hlen : F.length = F_L.length + F_N.length := F_L.smash_length hInd F_N hf hg hex
  let P₁ : Fin F_L.length → Prop := fun i => Nonempty (F_L.subquotient i ≃ₗ[Λ] Δ ω)
  let P₂ : Fin F_N.length → Prop := fun i => Nonempty (F_N.subquotient i ≃ₗ[Λ] Δ ω)
  let Q : Fin F.length → Prop := fun i => Nonempty (F.subquotient i ≃ₗ[Λ] Δ ω)
  let eFin : Fin F_L.length ⊕ Fin F_N.length ≃ Fin F.length :=
    (finSumFinEquiv (m := F_L.length) (n := F_N.length)).trans
      (Fin.castOrderIso hlen.symm).toEquiv
  have hPQ : ∀ s : Fin F_L.length ⊕ Fin F_N.length, Sum.elim P₁ P₂ s ↔ Q (eFin s) := by
    rintro (i₁ | i₂)
    · have hlt : (finSumFinEquiv (Sum.inl (β := Fin F_N.length) i₁)).val < F_L.length := by
        simp
      have heq : F.subquotient (eFin (Sum.inl i₁)) ≃ₗ[Λ] F_L.subquotient i₁ := by
        have h1 : (F.step (eFin (Sum.inl i₁)).castSucc) =
            (smashStep F_L.step F_N.step f g
              (finSumFinEquiv (Sum.inl (β := Fin F_N.length) i₁)).castSucc) := (rfl)
        have h2 : (F.step (eFin (Sum.inl i₁)).succ) =
            (smashStep F_L.step F_N.step f g
              (finSumFinEquiv (Sum.inl (β := Fin F_N.length) i₁)).succ) := (rfl)
        exact (Submodule.subquotientEquivOfEq _ _ _ _ h1 h2).trans
          ((smashSubquotientEquivLeft F_L F_N hf hlt).trans
            (subquotientCongrIndex F_L (Fin.ext (by simp))))
      exact ⟨fun ⟨e⟩ => ⟨heq.trans e⟩, fun ⟨e⟩ => ⟨heq.symm.trans e⟩⟩
    · have hge : F_L.length ≤
          (finSumFinEquiv (Sum.inr (α := Fin F_L.length) i₂)).val := by simp
      have heq : F.subquotient (eFin (Sum.inr i₂)) ≃ₗ[Λ] F_N.subquotient i₂ := by
        have h1 : (F.step (eFin (Sum.inr i₂)).castSucc) =
            (smashStep F_L.step F_N.step f g
              (finSumFinEquiv (Sum.inr (α := Fin F_L.length) i₂)).castSucc) := (rfl)
        have h2 : (F.step (eFin (Sum.inr i₂)).succ) =
            (smashStep F_L.step F_N.step f g
              (finSumFinEquiv (Sum.inr (α := Fin F_L.length) i₂)).succ) := (rfl)
        exact (Submodule.subquotientEquivOfEq _ _ _ _ h1 h2).trans
          ((smashSubquotientEquivRight F_L F_N hg hfg hge).trans
            (subquotientCongrIndex F_N (Fin.ext (by simp))))
      exact ⟨fun ⟨e⟩ => ⟨heq.trans e⟩, fun ⟨e⟩ => ⟨heq.symm.trans e⟩⟩
  let eSum : { s : Fin F_L.length ⊕ Fin F_N.length // Sum.elim P₁ P₂ s } ≃
      { i₁ : Fin F_L.length // P₁ i₁ } ⊕ { i₂ : Fin F_N.length // P₂ i₂ } :=
    { toFun := fun ⟨s, hs⟩ => match s with
        | Sum.inl i₁ => Sum.inl ⟨i₁, hs⟩
        | Sum.inr i₂ => Sum.inr ⟨i₂, hs⟩
      invFun := Sum.elim (fun ⟨i₁, h⟩ => ⟨Sum.inl i₁, h⟩) (fun ⟨i₂, h⟩ => ⟨Sum.inr i₂, h⟩)
      left_inv := by rintro ⟨i₁ | i₂, h⟩ <;> rfl
      right_inv := by rintro (⟨i₁, h⟩ | ⟨i₂, h⟩) <;> rfl }
  rw [DeltaFiltration.multiplicity_def, DeltaFiltration.multiplicity_def,
    DeltaFiltration.multiplicity_def]
  rw [← Nat.card_congr (eSum.symm.trans (Equiv.subtypeEquiv eFin hPQ)), Nat.card_sum]

/-- Transporting a $\Delta$-filtration along a $\Lambda$-linear equivalence preserves all factor
multiplicities. -/
@[simp]
theorem DeltaFiltration.multiplicity_congr {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {M M' : FGModuleCat.{v} Λ}
    (F : DeltaFiltration Δ M) (e : M ≃ₗ[Λ] M') (ω : Ω) :
    (F.congr e).multiplicity ω = F.multiplicity ω := by
  rw [DeltaFiltration.multiplicity_def, DeltaFiltration.multiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  let eqv := LinearMap.mapSubquotientEquivOfInjective (e : M →ₗ[Λ] M') e.injective
    (F.step i.castSucc) (F.step i.succ)
  exact ⟨fun ⟨iso⟩ => ⟨eqv.symm.trans iso⟩, fun ⟨iso⟩ => ⟨eqv.trans iso⟩⟩

/-- Every factor multiplicity of the trivial $\Delta$-filtration on a subsingleton module is zero.
-/
@[simp]
theorem DeltaFiltration.multiplicity_ofSubsingleton {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) [Subsingleton M] (ω : Ω) :
    (DeltaFiltration.ofSubsingleton Δ M).multiplicity ω = 0 := by
  rw [DeltaFiltration.multiplicity_def]
  have : IsEmpty { i // Nonempty ((ofSubsingleton Δ M).subquotient i ≃ₗ[Λ] Δ ω) } :=
    ⟨fun ⟨i, _⟩ => Fin.elim0 i⟩
  exact Nat.card_of_isEmpty

/-- Lower-half step formula for a glued $\Delta$-filtration. -/
theorem DeltaFiltration.smash_step_of_le {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L)
    (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    {k : Fin (F_L.smash hInd F_N hf hg hex).length.succ} (h : k.val ≤ F_L.length) :
    (F_L.smash hInd F_N hf hg hex).step k =
      (F_L.step ⟨k.val, Nat.lt_succ_of_le h⟩).map f :=
  smashStep_of_le F_L.step F_N.step f g h

/-- Upper-half step formula for a glued $\Delta$-filtration. -/
theorem DeltaFiltration.smash_step_of_ge {Λ : Type u} [Ring Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} {L M N : FGModuleCat.{v} Λ}
    (F_L : DeltaFiltration Δ L)
    (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    (F_N : DeltaFiltration Δ N)
    {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    {k : Fin (F_L.smash hInd F_N hf hg hex).length.succ} (h : F_L.length ≤ k.val) :
    (F_L.smash hInd F_N hf hg hex).step k =
      (F_N.step ⟨k.val - F_L.length, by
        have hk : k.val < F_L.length + F_N.length + 1 :=
          (F_L.smash_length hInd F_N hf hg hex) ▸ k.isLt
        omega⟩).comap g :=
  smashStep_of_ge F_L.step_last F_N.step_zero (LinearMap.exact_iff.mp hex).symm h

end Papers.arxiv_2105_02355
