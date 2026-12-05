module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import PaperLib.Topology.DomainTopology.DirectedSpace
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Definitions for Functions on Products of Pseudocompact Spaces

Core definitions and basic API for Evgenii Reznichenko, *Functions on products of pseudocompact
spaces* (`arXiv:2109.09716`): coordinate-subset projections $\pi^X_B$, fiber splices $p(X, y)$,
fiber restrictions $r(f, X, y)$, product currying $\Lambda^X_B$, separate continuity on binary,
ternary, and arbitrary indexed products, spaces $SC_p(X, Z)$ of separately continuous maps under
pointwise convergence, $n$-separate continuity, and $n$-$\beta$-extendability.

## Main declarations

- `Papers.arxiv_2109_09716.projSet`, `Papers.arxiv_2109_09716.continuous_projSet`: natural
  projection $\pi^X_B : \prod_{\alpha \in A} X_\alpha \to \prod_{\alpha \in B} X_\alpha$.
- `Papers.arxiv_2109_09716.spliceSet`, `Papers.arxiv_2109_09716.continuous_spliceSet`,
  `Papers.arxiv_2109_09716.spliceSet_projSet`: fiber splice map $p(X, y)$ and section identities.
- `Papers.arxiv_2109_09716.fiberRestrict`, `Papers.arxiv_2109_09716.fiberRestrict_projSet`,
  `Papers.arxiv_2109_09716.fiberRestrict_subset_eq`: fiber restriction $r(f, X, y)$ and nested
  subset composition.
- `Papers.arxiv_2109_09716.currySet`, `Papers.arxiv_2109_09716.currySetHomeomorph`: product
  currying homeomorphism $\Lambda^X_B$.
- `Papers.arxiv_2109_09716.IsSeparatelyContinuous₃`,
  `Papers.arxiv_2109_09716.IsSeparatelyContinuousPi`,
  `Papers.arxiv_2109_09716.PointwiseSeparatelyContinuousMap`,
  `Papers.arxiv_2109_09716.currySetSeparatelyContinuousHomeomorph`: separate continuity (reusing
  `TopologicalSpace.SeparatelyContinuous` for binary products) and pointwise spaces $SC_p(X, Z)$.
- `Papers.arxiv_2109_09716.IsNSeparatelyContinuous`,
  `Papers.arxiv_2109_09716.isNSeparatelyContinuous_one_iff_isSeparatelyContinuousPi`,
  `Papers.arxiv_2109_09716.ExtendsContinuously₂`,
  `Papers.arxiv_2109_09716.ExtendsSeparatelyContinuous₂`,
  `Papers.arxiv_2109_09716.ExtendsSeparatelyContinuous₃`,
  `Papers.arxiv_2109_09716.ExtendsSeparatelyContinuousPi`,
  `Papers.arxiv_2109_09716.IsNBetaExtendable`: $n$-separate continuity and
  $n$-$\beta$-extendability.

## Source correspondence

- `scfps.tex` Section 2 (lines 149–232):
  - Projections $\pi^X_B$, splices $p(X, y)$, restrictions $r(f, X, y)$, and currying
    $\Lambda^X_B$ (lines 149–190): `projSet`, `spliceSet`, `fiberRestrict`, `currySet`,
    `currySetHomeomorph`, `PointwiseSeparatelyContinuousMap`,
    `currySetSeparatelyContinuousHomeomorph`.
  - Unlabelled Definition (lines 222–230) and remark (line 232): `IsNSeparatelyContinuous`,
    `IsNBetaExtendable`, `isNSeparatelyContinuous_one_iff_isSeparatelyContinuousPi`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

/-! ### Coordinate projections, fiber splices, and fiber restrictions -/

section ProductRestrictions

variable {A : Type*} (X : A → Type*)

/-- Natural coordinate projection $\pi^X_B : \prod_{\alpha \in A} X_\alpha \to
\prod_{\alpha \in B} X_\alpha$ onto a subset $B \subseteq A$. -/
@[expose] def projSet (B : Set A) (z : ∀ α, X α) : ∀ b : B, X b.1 :=
  fun b ↦ z b.1

/-- Defining equation for `projSet`. -/
theorem projSet_def (B : Set A) (z : ∀ α, X α) :
    projSet X B z = fun b : B ↦ z b.1 :=
  rfl

/-- Evaluation of `projSet` at a coordinate `b : B`. -/
@[simp, grind =]
theorem projSet_apply (B : Set A) (z : ∀ α, X α) (b : B) :
    projSet X B z b = z b.1 :=
  rfl

/-- `projSet X B` is continuous in the product topology. -/
theorem continuous_projSet [∀ α, TopologicalSpace (X α)] (B : Set A) :
    Continuous (projSet X B) :=
  continuous_pi fun b ↦ continuous_apply b.1

variable {X}

/-- Fiber splice map $p(X, y) : \prod_{\alpha \in B} X_\alpha \to \prod_{\alpha \in A} X_\alpha$
combining $x \in \prod_{\alpha \in B} X_\alpha$ with
$y \in \prod_{\alpha \in A \setminus B} X_\alpha$. -/
@[expose] noncomputable def spliceSet (B : Set A) (y : ∀ c : (Bᶜ : Set A), X c.1)
    (x : ∀ b : B, X b.1) : ∀ α, X α := by
  classical
  exact fun α ↦ if h : α ∈ B then x ⟨α, h⟩ else y ⟨α, h⟩

/-- Evaluation of `spliceSet` at a coordinate `α ∈ B`. -/
@[simp, grind =]
theorem spliceSet_apply_of_mem {B : Set A} {y : ∀ c : (Bᶜ : Set A), X c.1}
    {x : ∀ b : B, X b.1} {α : A} (h : α ∈ B) :
    spliceSet B y x α = x ⟨α, h⟩ := by
  classical
  simp [spliceSet, h]

/-- Evaluation of `spliceSet` at a coordinate `α ∉ B`. -/
@[simp, grind =]
theorem spliceSet_apply_of_notMem {B : Set A} {y : ∀ c : (Bᶜ : Set A), X c.1}
    {x : ∀ b : B, X b.1} {α : A} (h : α ∉ B) :
    spliceSet B y x α = y ⟨α, h⟩ := by
  classical
  simp [spliceSet, h]

/-- Projecting `spliceSet B y x` onto `B` recovers `x`. -/
@[simp, grind =]
theorem projSet_spliceSet_left (B : Set A) (y : ∀ c : (Bᶜ : Set A), X c.1)
    (x : ∀ b : B, X b.1) :
    projSet X B (spliceSet B y x) = x := by
  ext ⟨α, h⟩
  simp [h]

/-- Projecting `spliceSet B y x` onto `Bᶜ` recovers `y`. -/
@[simp, grind =]
theorem projSet_spliceSet_right (B : Set A) (y : ∀ c : (Bᶜ : Set A), X c.1)
    (x : ∀ b : B, X b.1) :
    projSet X Bᶜ (spliceSet B y x) = y := by
  ext ⟨α, h⟩
  have hnot : α ∉ B := h
  simp [hnot]

/-- Re-splicing the `Bᶜ` and `B` projections of `z` recovers `z`. -/
@[simp, grind =]
theorem spliceSet_projSet (B : Set A) (z : ∀ α, X α) :
    spliceSet B (projSet X Bᶜ z) (projSet X B z) = z := by
  ext α
  by_cases h : α ∈ B <;> simp [h]

/-- `spliceSet B y` is continuous in the product topology. -/
theorem continuous_spliceSet [∀ α, TopologicalSpace (X α)] (B : Set A)
    (y : ∀ c : (Bᶜ : Set A), X c.1) :
    Continuous (spliceSet B y) := by
  refine continuous_pi fun α ↦ ?_
  by_cases h : α ∈ B
  · simpa [h] using (continuous_apply (⟨α, h⟩ : B))
  · simpa [h] using (continuous_const : Continuous fun _ : ∀ b : B, X b.1 ↦ y ⟨α, h⟩)

/-- Fiber restriction $r(f, X, y)(x) = f(p(X, y)(x))$ of $f : \prod_{\alpha \in A} X_\alpha \to Z$
at fixed complementary coordinates $y \in \prod_{\alpha \in A \setminus B} X_\alpha$. -/
@[expose] noncomputable def fiberRestrict {Z : Type*} (B : Set A) (f : (∀ α, X α) → Z)
    (y : ∀ c : (Bᶜ : Set A), X c.1) (x : ∀ b : B, X b.1) : Z :=
  f (spliceSet B y x)

/-- Defining equation for `fiberRestrict`. -/
theorem fiberRestrict_def {Z : Type*} (B : Set A) (f : (∀ α, X α) → Z)
    (y : ∀ c : (Bᶜ : Set A), X c.1) (x : ∀ b : B, X b.1) :
    fiberRestrict B f y x = f (spliceSet B y x) :=
  rfl

/-- Evaluation of `fiberRestrict` at `x`. -/
@[simp, grind =]
theorem fiberRestrict_apply {Z : Type*} (B : Set A) (f : (∀ α, X α) → Z)
    (y : ∀ c : (Bᶜ : Set A), X c.1) (x : ∀ b : B, X b.1) :
    fiberRestrict B f y x = f (spliceSet B y x) :=
  rfl

/-- Evaluating `fiberRestrict B f` at the projections of `z` recovers `f z`. -/
theorem fiberRestrict_projSet {Z : Type*} (B : Set A) (f : (∀ α, X α) → Z) (z : ∀ α, X α) :
    fiberRestrict B f (projSet X Bᶜ z) (projSet X B z) = f z := by
  simp [fiberRestrict]

/-- Restricting `fiberRestrict D f y'` further to a subset `C ⊆ D` via
`w : ∀ d : {d : D | d.1 ∉ C}, X d.1.1` equals a single fiber restriction `fiberRestrict C f y''`
for an explicit `y'' : ∀ c : (Cᶜ : Set A), X c.1`. -/
theorem fiberRestrict_subset_eq {Z : Type*} {C D : Set A} (hCD : C ⊆ D)
    (f : (∀ α, X α) → Z) (y' : ∀ d : (Dᶜ : Set A), X d.1)
    (w : ∀ d : ({d : D | d.1 ∉ C} : Set D), X d.1.1) :
    ∃ y'' : ∀ c : (Cᶜ : Set A), X c.1,
      ∀ x : ∀ c : C, X c.1,
        fiberRestrict D f y'
          (spliceSet (X := fun d : D ↦ X d.1) {d : D | d.1 ∈ C} w
            (fun c : {d : D | d.1 ∈ C} ↦ x ⟨c.1.1, c.2⟩)) =
        fiberRestrict C f y'' x := by
  classical
  refine ⟨fun c : (Cᶜ : Set A) ↦
      if hD : c.1 ∈ D then w ⟨⟨c.1, hD⟩, c.2⟩ else y' ⟨c.1, hD⟩, fun x ↦ ?_⟩
  simp only [fiberRestrict_apply]
  congr 1
  ext α
  by_cases hC : α ∈ C
  · have hD : α ∈ D := hCD hC
    simp [hC, hD]
  · by_cases hD : α ∈ D
    · simp [hC, hD]
    · simp [hC, hD]

end ProductRestrictions

/-! ### Product currying and separate continuity -/

section SeparateContinuity

variable {A : Type*} {X : A → Type*}

/-- Natural currying map
$\Lambda^X_B : Z^X \to (Z^{\prod_{\alpha \notin B} X_\alpha})^{\prod_{\alpha \in B} X_\alpha}$
sending $f$ to $x \mapsto (y \mapsto f(p(X, y)(x)))$. -/
@[expose] noncomputable def currySet {Z : Type*} (B : Set A) (f : (∀ α, X α) → Z) :
    (∀ b : B, X b.1) → (∀ c : (Bᶜ : Set A), X c.1) → Z :=
  fun x y ↦ fiberRestrict B f y x

/-- Evaluation of `currySet B f`. -/
@[simp, grind =]
theorem currySet_apply {Z : Type*} (B : Set A) (f : (∀ α, X α) → Z)
    (x : ∀ b : B, X b.1) (y : ∀ c : (Bᶜ : Set A), X c.1) :
    currySet B f x y = f (spliceSet B y x) :=
  rfl

/-- Inverse of `currySet B`. -/
@[expose] def uncurrySet {Z : Type*} (B : Set A)
    (g : (∀ b : B, X b.1) → (∀ c : (Bᶜ : Set A), X c.1) → Z) (z : ∀ α, X α) : Z :=
  g (projSet X B z) (projSet X Bᶜ z)

/-- Evaluation of `uncurrySet B g`. -/
@[simp, grind =]
theorem uncurrySet_apply {Z : Type*} (B : Set A)
    (g : (∀ b : B, X b.1) → (∀ c : (Bᶜ : Set A), X c.1) → Z) (z : ∀ α, X α) :
    uncurrySet B g z = g (projSet X B z) (projSet X Bᶜ z) :=
  rfl

/-- The natural bijection $\Lambda^X_B$ is a homeomorphism in the product (pointwise convergence)
topology. -/
@[expose] noncomputable def currySetHomeomorph (X : A → Type*) (Z : Type*) [TopologicalSpace Z]
    (B : Set A) :
    ((∀ α, X α) → Z) ≃ₜ ((∀ b : B, X b.1) → (∀ c : (Bᶜ : Set A), X c.1) → Z) where
  toFun := currySet B
  invFun := uncurrySet B
  left_inv f := by
    ext z
    simp
  right_inv g := by
    ext x y
    simp
  continuous_toFun := continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_apply _
  continuous_invFun := continuous_pi fun z ↦
    (continuous_apply (projSet X Bᶜ z)).comp (continuous_apply (projSet X B z))

/-- Evaluation of `currySetHomeomorph`. -/
@[simp, grind =]
theorem currySetHomeomorph_apply (X : A → Type*) (Z : Type*) [TopologicalSpace Z]
    (B : Set A) (f : (∀ α, X α) → Z) (x : ∀ b : B, X b.1) (y : ∀ c : (Bᶜ : Set A), X c.1) :
    currySetHomeomorph X Z B f x y = f (spliceSet B y x) :=
  rfl

/-- Inverse evaluation of `currySetHomeomorph`. -/
@[simp, grind =]
theorem currySetHomeomorph_symm_apply (X : A → Type*) (Z : Type*) [TopologicalSpace Z]
    (B : Set A) (g : (∀ b : B, X b.1) → (∀ c : (Bᶜ : Set A), X c.1) → Z) (z : ∀ α, X α) :
    (currySetHomeomorph X Z B).symm g z = g (projSet X B z) (projSet X Bᶜ z) :=
  rfl

/-- Single-coordinate update on an indexed dependent function without requiring `[DecidableEq A]`
in signatures. -/
@[expose] noncomputable def singleUpdate (z : ∀ β, X β) (α : A) (u : X α) : ∀ β, X β := by
  classical
  exact Function.update z α u

/-- Evaluation of `singleUpdate` at `α`. -/
@[simp, grind =]
theorem singleUpdate_self (z : ∀ β, X β) (α : A) (u : X α) :
    singleUpdate z α u α = u := by
  classical
  simp [singleUpdate]

/-- Evaluation of `singleUpdate` at `β ≠ α`. -/
@[simp, grind =]
theorem singleUpdate_of_ne (z : ∀ β, X β) {α β : A} (h : β ≠ α) (u : X α) :
    singleUpdate z α u β = z β := by
  classical
  simp [singleUpdate, h]

/-- Separate continuity of a function `f : X₁ × X₂ × X₃ → Z` on a ternary product. -/
@[expose] def IsSeparatelyContinuous₃ {X₁ X₂ X₃ Z : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace Z]
    (f : X₁ × X₂ × X₃ → Z) : Prop :=
  (∀ (x₂ : X₂) (x₃ : X₃), Continuous fun x₁ : X₁ ↦ f (x₁, x₂, x₃)) ∧
    (∀ (x₁ : X₁) (x₃ : X₃), Continuous fun x₂ : X₂ ↦ f (x₁, x₂, x₃)) ∧
    (∀ (x₁ : X₁) (x₂ : X₂), Continuous fun x₃ : X₃ ↦ f (x₁, x₂, x₃))

/-- Characterization of `IsSeparatelyContinuous₃`. -/
@[simp, grind =]
theorem isSeparatelyContinuous₃_iff {X₁ X₂ X₃ Z : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace Z] {f : X₁ × X₂ × X₃ → Z} :
    IsSeparatelyContinuous₃ f ↔
      (∀ (x₂ : X₂) (x₃ : X₃), Continuous fun x₁ : X₁ ↦ f (x₁, x₂, x₃)) ∧
        (∀ (x₁ : X₁) (x₃ : X₃), Continuous fun x₂ : X₂ ↦ f (x₁, x₂, x₃)) ∧
        (∀ (x₁ : X₁) (x₂ : X₂), Continuous fun x₃ : X₃ ↦ f (x₁, x₂, x₃)) :=
  Iff.rfl

/-- Separate continuity of a function `f : (∀ α : A, X α) → Z` on an indexed product: each
single-coordinate section is continuous. -/
@[expose] def IsSeparatelyContinuousPi {X : A → Type*} [∀ α, TopologicalSpace (X α)] {Z : Type*}
    [TopologicalSpace Z] (f : (∀ α, X α) → Z) : Prop :=
  ∀ (α : A) (z : ∀ β, X β), Continuous fun x : X α ↦ f (singleUpdate z α x)

/-- Characterization of `IsSeparatelyContinuousPi`. -/
@[simp, grind =]
theorem isSeparatelyContinuousPi_iff {X : A → Type*} [∀ α, TopologicalSpace (X α)] {Z : Type*}
    [TopologicalSpace Z] {f : (∀ α, X α) → Z} :
    IsSeparatelyContinuousPi f ↔
      ∀ (α : A) (z : ∀ β, X β), Continuous fun x : X α ↦ f (singleUpdate z α x) :=
  Iff.rfl

/-- Every jointly continuous function on an indexed product is separately continuous. -/
theorem Continuous.isSeparatelyContinuousPi {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    {Z : Type*} [TopologicalSpace Z] {f : (∀ α, X α) → Z} (hf : Continuous f) :
    IsSeparatelyContinuousPi f := by
  intro α z
  refine hf.comp (continuous_pi fun β ↦ ?_)
  by_cases hβα : β = α
  · subst hβα
    simpa [singleUpdate_self] using continuous_id'
  · simpa [singleUpdate_of_ne z hβα] using
      (continuous_const : Continuous fun _ : X α ↦ z β)

/-- Every jointly continuous function on a ternary product is separately continuous. -/
theorem Continuous.isSeparatelyContinuous₃ {X₁ X₂ X₃ Z : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] [TopologicalSpace Z] {f : X₁ × X₂ × X₃ → Z}
    (hf : Continuous f) : IsSeparatelyContinuous₃ f :=
  ⟨fun _ _ ↦ hf.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)),
   fun _ _ ↦ hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)),
   fun _ _ ↦ hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩

/-- Space $SC_p(X, Z)$ of separately continuous functions on $X = \prod_{\alpha \in A} X_\alpha$
into $Z$, equipped with the topology of pointwise convergence. -/
structure PointwiseSeparatelyContinuousMap (X : A → Type*) [∀ α, TopologicalSpace (X α)]
    (Z : Type*) [TopologicalSpace Z] where
  /-- Underlying function on the product space. -/
  toFun : (∀ α, X α) → Z
  /-- Separate continuity of `toFun`. -/
  separatelyContinuous' : IsSeparatelyContinuousPi toFun

namespace PointwiseSeparatelyContinuousMap

variable [∀ α, TopologicalSpace (X α)] {Z : Type*} [TopologicalSpace Z]

instance instFunLike : FunLike (PointwiseSeparatelyContinuousMap X Z) (∀ α, X α) Z where
  coe := PointwiseSeparatelyContinuousMap.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr 1

@[ext]
theorem ext {f g : PointwiseSeparatelyContinuousMap X Z} (h : ∀ z, f z = g z) : f = g :=
  DFunLike.ext _ _ h

theorem isSeparatelyContinuousPi (f : PointwiseSeparatelyContinuousMap X Z) :
    IsSeparatelyContinuousPi f :=
  f.separatelyContinuous'

instance instTopologicalSpace : TopologicalSpace (PointwiseSeparatelyContinuousMap X Z) :=
  TopologicalSpace.induced DFunLike.coe inferInstance

theorem isInducing_coeFn :
    Topology.IsInducing (DFunLike.coe : PointwiseSeparatelyContinuousMap X Z → (∀ α, X α) → Z) :=
  ⟨rfl⟩

theorem isEmbedding_coeFn :
    Topology.IsEmbedding (DFunLike.coe : PointwiseSeparatelyContinuousMap X Z → (∀ α, X α) → Z) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩

theorem continuous_iff_forall_eval {W : Type*} [TopologicalSpace W]
    {g : W → PointwiseSeparatelyContinuousMap X Z} :
    Continuous g ↔ ∀ z : ∀ α, X α, Continuous fun w ↦ g w z := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]
  rfl

end PointwiseSeparatelyContinuousMap

private lemma isSeparatelyContinuousPi_curry_left [∀ α, TopologicalSpace (X α)]
    {Z : Type*} [TopologicalSpace Z] (B : Set A)
    {f : (∀ α, X α) → Z} (hf : IsSeparatelyContinuousPi f) (x : ∀ b : B, X b.1) :
    IsSeparatelyContinuousPi (fun y : ∀ c : (Bᶜ : Set A), X c.1 ↦ f (spliceSet B y x)) := by
  intro c y
  have hslice := hf c.1 (spliceSet B y x)
  have heq : (fun u : X c.1 ↦ f (spliceSet B (singleUpdate y c u) x)) =
      (fun u : X c.1 ↦ f (singleUpdate (spliceSet B y x) c.1 u)) := by
    ext u
    congr 1
    ext α
    by_cases hαc : α = c.1
    · subst hαc
      have hnot : (c : A) ∉ B := c.2
      simp [hnot]
    · by_cases hB : α ∈ B
      · simp [hB, hαc]
      · have hne : (⟨α, hB⟩ : (Bᶜ : Set A)) ≠ c := fun h ↦ hαc (congrArg Subtype.val h)
        simp [hB, hne, hαc]
  change Continuous (fun u : X c.1 ↦ f (spliceSet B (singleUpdate y c u) x))
  rw [heq]
  exact hslice

private lemma isSeparatelyContinuousPi_curry_outer [∀ α, TopologicalSpace (X α)]
    {Z : Type*} [TopologicalSpace Z] (B : Set A)
    {f : (∀ α, X α) → Z} (hf : IsSeparatelyContinuousPi f) :
    IsSeparatelyContinuousPi (X := fun b : B ↦ X b.1)
      (fun x : ∀ b : B, X b.1 ↦
        (⟨fun y ↦ f (spliceSet B y x), isSeparatelyContinuousPi_curry_left B hf x⟩ :
          PointwiseSeparatelyContinuousMap (fun c : (Bᶜ : Set A) ↦ X c.1) Z)) := by
  intro b x
  rw [PointwiseSeparatelyContinuousMap.continuous_iff_forall_eval]
  intro y
  have hslice := hf b.1 (spliceSet B y x)
  have heq : (fun u : X b.1 ↦ f (spliceSet B y (singleUpdate x b u))) =
      (fun u : X b.1 ↦ f (singleUpdate (spliceSet B y x) b.1 u)) := by
    ext u
    congr 1
    ext α
    by_cases hαb : α = b.1
    · subst hαb
      simp [b.2]
    · by_cases hB : α ∈ B
      · have hne : (⟨α, hB⟩ : B) ≠ b := fun h ↦ hαb (congrArg Subtype.val h)
        simp [hB, hne, hαb]
      · simp [hB, hαb]
  change Continuous (fun u : X b.1 ↦ f (spliceSet B y (singleUpdate x b u)))
  rw [heq]
  exact hslice

private lemma isSeparatelyContinuousPi_uncurry [∀ α, TopologicalSpace (X α)]
    {Z : Type*} [TopologicalSpace Z] (B : Set A)
    (g : PointwiseSeparatelyContinuousMap (fun b : B ↦ X b.1)
      (PointwiseSeparatelyContinuousMap (fun c : (Bᶜ : Set A) ↦ X c.1) Z)) :
    IsSeparatelyContinuousPi (fun z : ∀ α, X α ↦ g (projSet X B z) (projSet X Bᶜ z)) := by
  intro α z
  by_cases hB : α ∈ B
  · have houter := g.isSeparatelyContinuousPi ⟨α, hB⟩ (projSet X B z)
    rw [PointwiseSeparatelyContinuousMap.continuous_iff_forall_eval] at houter
    have hspec := houter (projSet X Bᶜ z)
    have heq : (fun u : X α ↦ g (projSet X B (singleUpdate z α u))
        (projSet X Bᶜ (singleUpdate z α u))) =
        (fun u : X α ↦ g (singleUpdate (projSet X B z) ⟨α, hB⟩ u) (projSet X Bᶜ z)) := by
      ext u
      have h1 : projSet X B (singleUpdate z α u) =
          singleUpdate (projSet X B z) ⟨α, hB⟩ u := by
        ext ⟨β, hβB⟩
        by_cases hβα : β = α
        · subst hβα
          simp
        · have hne : (⟨β, hβB⟩ : B) ≠ ⟨α, hB⟩ := fun h ↦ hβα (congrArg Subtype.val h)
          simp [hβα, hne]
      have h2 : projSet X Bᶜ (singleUpdate z α u) = projSet X Bᶜ z := by
        ext ⟨γ, hγB⟩
        have hγα : γ ≠ α := fun h ↦ hγB (h ▸ hB)
        simp [hγα]
      rw [h1, h2]
    change Continuous (fun u : X α ↦
      g (projSet X B (singleUpdate z α u)) (projSet X Bᶜ (singleUpdate z α u)))
    rw [heq]
    exact hspec
  · have hinner := (g (projSet X B z)).isSeparatelyContinuousPi ⟨α, hB⟩ (projSet X Bᶜ z)
    have heq : (fun u : X α ↦ g (projSet X B (singleUpdate z α u))
        (projSet X Bᶜ (singleUpdate z α u))) =
        (fun u : X α ↦ g (projSet X B z) (singleUpdate (projSet X Bᶜ z) ⟨α, hB⟩ u)) := by
      ext u
      have h1 : projSet X B (singleUpdate z α u) = projSet X B z := by
        ext ⟨β, hβB⟩
        have hβα : β ≠ α := fun h ↦ hB (h ▸ hβB)
        simp [hβα]
      have h2 : projSet X Bᶜ (singleUpdate z α u) =
          singleUpdate (projSet X Bᶜ z) ⟨α, hB⟩ u := by
        ext ⟨γ, hγB⟩
        by_cases hγα : γ = α
        · subst hγα
          simp
        · have hne : (⟨γ, hγB⟩ : (Bᶜ : Set A)) ≠ ⟨α, hB⟩ := fun h ↦ hγα (congrArg Subtype.val h)
          simp [hγα, hne]
      rw [h1, h2]
    change Continuous (fun u : X α ↦
      g (projSet X B (singleUpdate z α u)) (projSet X Bᶜ (singleUpdate z α u)))
    rw [heq]
    exact hinner

/-- Homeomorphism $SC_p(\prod_{\alpha \in A} X_\alpha, Z) \simeq_t
SC_p(\prod_{\alpha \in B} X_\alpha, SC_p(\prod_{\alpha \notin B} X_\alpha, Z))$ induced by
currying $\Lambda^X_B$. -/
noncomputable def currySetSeparatelyContinuousHomeomorph (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] (Z : Type*) [TopologicalSpace Z] (B : Set A) :
    PointwiseSeparatelyContinuousMap X Z ≃ₜ
      PointwiseSeparatelyContinuousMap (fun b : B ↦ X b.1)
        (PointwiseSeparatelyContinuousMap (fun c : (Bᶜ : Set A) ↦ X c.1) Z) where
  toFun f :=
    ⟨fun x ↦ ⟨fun y ↦ f (spliceSet B y x), isSeparatelyContinuousPi_curry_left B f.2 x⟩,
     isSeparatelyContinuousPi_curry_outer B f.2⟩
  invFun g :=
    ⟨fun z ↦ g (projSet X B z) (projSet X Bᶜ z), isSeparatelyContinuousPi_uncurry B g⟩
  left_inv f := by
    ext z
    change f (spliceSet B (projSet X Bᶜ z) (projSet X B z)) = f z
    simp
  right_inv g := by
    ext x y
    change g (projSet X B (spliceSet B y x)) (projSet X Bᶜ (spliceSet B y x)) = g x y
    simp
  continuous_toFun := by
    rw [PointwiseSeparatelyContinuousMap.continuous_iff_forall_eval]
    intro x
    rw [PointwiseSeparatelyContinuousMap.continuous_iff_forall_eval]
    intro y
    exact (continuous_apply (spliceSet B y x)).comp
      PointwiseSeparatelyContinuousMap.isInducing_coeFn.continuous
  continuous_invFun := by
    rw [PointwiseSeparatelyContinuousMap.continuous_iff_forall_eval]
    intro z
    have h1 : Continuous (fun g : PointwiseSeparatelyContinuousMap (fun b : B ↦ X b.1)
        (PointwiseSeparatelyContinuousMap (fun c : (Bᶜ : Set A) ↦ X c.1) Z) ↦
          g (projSet X B z)) :=
      (continuous_apply (projSet X B z)).comp
        PointwiseSeparatelyContinuousMap.isInducing_coeFn.continuous
    exact ((continuous_apply (projSet X Bᶜ z)).comp
      PointwiseSeparatelyContinuousMap.isInducing_coeFn.continuous).comp h1

end SeparateContinuity

/-! ### $n$-separate continuity and $n$-$\beta$-extendability -/

section NExtendability

variable {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]

/-- A function $f : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ is *$n$-separately continuous*
if $r(f, X, y) : \prod_{\alpha \in B} X_\alpha \to \mathbb{R}$ is continuous for every finite
subset $B \subseteq A$ of cardinality $|B| \le n$ and every
$y \in \prod_{\alpha \in A \setminus B} X_\alpha$. -/
@[expose] def IsNSeparatelyContinuous (n : ℕ) (f : (∀ α, X α) → ℝ) : Prop :=
  ∀ (B : Set A), B.Finite → B.ncard ≤ n →
    ∀ (y : ∀ c : (Bᶜ : Set A), X c.1), Continuous (fiberRestrict B f y)

/-- Characterization of `IsNSeparatelyContinuous`. -/
@[simp, grind =]
theorem isNSeparatelyContinuous_iff {n : ℕ} {f : (∀ α, X α) → ℝ} :
    IsNSeparatelyContinuous n f ↔
      ∀ (B : Set A), B.Finite → B.ncard ≤ n →
        ∀ (y : ∀ c : (Bᶜ : Set A), X c.1), Continuous (fiberRestrict B f y) :=
  Iff.rfl

/-- Antitonicity of `IsNSeparatelyContinuous` in `n`. -/
theorem IsNSeparatelyContinuous.anti {m n : ℕ} (hmn : m ≤ n) {f : (∀ α, X α) → ℝ}
    (hf : IsNSeparatelyContinuous n f) : IsNSeparatelyContinuous m f :=
  fun B hBfin hBcard y ↦ hf B hBfin (hBcard.trans hmn) y

/-- Every jointly continuous function on an indexed product is $n$-separately continuous for
every $n$. -/
theorem Continuous.isNSeparatelyContinuous {f : (∀ α, X α) → ℝ} (hf : Continuous f) (n : ℕ) :
    IsNSeparatelyContinuous n f :=
  fun B _ _ y ↦ hf.comp (continuous_spliceSet B y)

/-- Separately continuous functions are exactly $1$-separately continuous functions. -/
theorem isNSeparatelyContinuous_one_iff_isSeparatelyContinuousPi {f : (∀ α, X α) → ℝ} :
    IsNSeparatelyContinuous 1 f ↔ IsSeparatelyContinuousPi f := by
  classical
  refine ⟨fun h α z ↦ ?_, fun h B hBfin hBcard y ↦ ?_⟩
  · have h1 := h {α} (Set.finite_singleton α) (by simp) (projSet X ({α}ᶜ : Set A) z)
    let e : X α → ∀ b : ({α} : Set A), X b.1 := fun u b ↦
      Eq.rec (motive := fun γ _ ↦ X γ) u (Set.mem_singleton_iff.mp b.2).symm
    have he_cont : Continuous e := by
      refine continuous_pi fun ⟨β, hβ⟩ ↦ ?_
      have hβα : β = α := Set.mem_singleton_iff.mp hβ
      subst hβα
      simpa [e] using continuous_id'
    have heq : (fun u : X α ↦ f (singleUpdate z α u)) =
        fiberRestrict {α} f (projSet X ({α}ᶜ : Set A) z) ∘ e := by
      ext u
      simp only [Function.comp_apply, fiberRestrict_apply]
      congr 1
    change Continuous (fun u : X α ↦ f (singleUpdate z α u))
    rw [heq]
    exact h1.comp he_cont
  · rcases (Set.ncard_le_one_iff_eq hBfin).mp hBcard with rfl | ⟨α, rfl⟩
    · have : Subsingleton (∀ b : (∅ : Set A), X b.1) := inferInstance
      exact continuous_of_discreteTopology
    · by_cases hne : Nonempty (X α)
      · have : Nonempty (X α) := hne
        let p : (∀ b : ({α} : Set A), X b.1) → X α := fun x ↦ x ⟨α, Set.mem_singleton α⟩
        let x₀ : ∀ b : ({α} : Set A), X b.1 := fun b ↦
          Eq.rec (motive := fun γ _ ↦ X γ) (Classical.arbitrary (X α))
            (Set.mem_singleton_iff.mp b.2).symm
        have hp_cont : Continuous p := continuous_apply _
        have hslice := h α (spliceSet {α} y x₀)
        have heq : fiberRestrict {α} f y =
            (fun u : X α ↦ f (singleUpdate (spliceSet {α} y x₀) α u)) ∘ p := by
          ext x
          simp only [Function.comp_apply, fiberRestrict_apply]
          congr 1
          ext β
          by_cases hβα : β = α
          · subst hβα
            simp [p]
          · simp [hβα]
        rw [heq]
        exact hslice.comp hp_cont
      · have : IsEmpty (X α) := not_nonempty_iff.mp hne
        have : IsEmpty (∀ b : ({α} : Set A), X b.1) :=
          ⟨fun x ↦ IsEmpty.false (x ⟨α, Set.mem_singleton α⟩)⟩
        exact continuous_of_discreteTopology

/-- A function $f : X_1 \times X_2 \to \mathbb{R}$ extends to a jointly continuous function on
$\beta X_1 \times \beta X_2$. -/
@[expose] def ExtendsContinuously₂ {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (f : X₁ × X₂ → ℝ) : Prop :=
  ∃ g : StoneCech X₁ × StoneCech X₂ → ℝ,
    Continuous g ∧
      ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, stoneCechUnit x₂) = f (x₁, x₂)

/-- A function $f : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function
on $\beta X_1 \times \beta X_2$. -/
@[expose] def ExtendsSeparatelyContinuous₂ {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (f : X₁ × X₂ → ℝ) : Prop :=
  ∃ g : StoneCech X₁ × StoneCech X₂ → ℝ,
    TopologicalSpace.SeparatelyContinuous g ∧
      ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, stoneCechUnit x₂) = f (x₁, x₂)

/-- A function $f : X_1 \times X_2 \times X_3 \to \mathbb{R}$ extends to a separately continuous
function on $\beta X_1 \times \beta X_2 \times \beta X_3$. -/
@[expose] def ExtendsSeparatelyContinuous₃ {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] (f : X₁ × X₂ × X₃ → ℝ) : Prop :=
  ∃ g : StoneCech X₁ × StoneCech X₂ × StoneCech X₃ → ℝ,
    IsSeparatelyContinuous₃ g ∧
      ∀ (x₁ : X₁) (x₂ : X₂) (x₃ : X₃),
        g (stoneCechUnit x₁, stoneCechUnit x₂, stoneCechUnit x₃) = f (x₁, x₂, x₃)

/-- A function $f : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ extends to a separately
continuous function on $\prod_{\alpha \in A} \beta X_\alpha$. -/
@[expose] def ExtendsSeparatelyContinuousPi {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    (f : (∀ α, X α) → ℝ) : Prop :=
  ∃ g : (∀ α, StoneCech (X α)) → ℝ,
    IsSeparatelyContinuousPi g ∧
      ∀ x : ∀ α, X α, g (fun α ↦ stoneCechUnit (x α)) = f x

/-- A function $f : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ is *$n$-$\beta$-extendable*
if for every finite subset $B \subseteq A$ with $|B| \le n$ and every
$y \in \prod_{\alpha \in A \setminus B} X_\alpha$, the fiber restriction
$r(f, X, y) : \prod_{\alpha \in B} X_\alpha \to \mathbb{R}$ extends to a separately continuous
function on $\prod_{\alpha \in B} \beta X_\alpha$. -/
@[expose] def IsNBetaExtendable (n : ℕ) (f : (∀ α, X α) → ℝ) : Prop :=
  ∀ (B : Set A), B.Finite → B.ncard ≤ n →
    ∀ (y : ∀ c : (Bᶜ : Set A), X c.1), ExtendsSeparatelyContinuousPi (fiberRestrict B f y)

/-- Characterization of `IsNBetaExtendable`. -/
@[simp, grind =]
theorem isNBetaExtendable_iff {n : ℕ} {f : (∀ α, X α) → ℝ} :
    IsNBetaExtendable n f ↔
      ∀ (B : Set A), B.Finite → B.ncard ≤ n →
        ∀ (y : ∀ c : (Bᶜ : Set A), X c.1), ExtendsSeparatelyContinuousPi (fiberRestrict B f y) :=
  Iff.rfl

/-- Antitonicity of `IsNBetaExtendable` in `n`. -/
theorem IsNBetaExtendable.anti {m n : ℕ} (hmn : m ≤ n) {f : (∀ α, X α) → ℝ}
    (hf : IsNBetaExtendable n f) : IsNBetaExtendable m f :=
  fun B hBfin hBcard y ↦ hf B hBfin (hBcard.trans hmn) y

end NExtendability

end Papers.arxiv_2109_09716
