module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2112_00327.Schubert.AffineClosure
public import Papers.arxiv_2112_00327.Schubert.Determinantal

/-!
# Schubert Cell Closures in $\mathrm{GL}_{\mathbb{N}}$ and $\mathrm{GL}_{\mathbb{N}} / B$

Formalizes the second half of Section 10 and Subsection 10.1 (`AG_Paper.tex`, lines 2693--2752) of
Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`), under
standard Lean axioms.

## Main declarations

* **Bruhat-order characterization of containment in $Y_\sigma$ and $\overline{B \sigma B}$**
  (Proposition `\label{prop: closed version of a schubert cell contains closure of the schubert`
  `cell}`, lines 2693--2701): `bruhatCellNat_le_ySubfunctor_iff`,
  `fppfBruhatCellNat_le_ySubfunctor_iff`, `bruhatClosureNat_le_ySubfunctor_iff`,
  `bruhatCellNat_le_bruhatClosureNat_iff`, `bruhatClosureNat_le_bruhatClosureNat_iff`.
* **Field coverings of $Y_\sigma$ and $\overline{B \sigma B}$ by Bruhat cells**
  (Proposition `\label{prop: y subfunctor is covered by schubert cells}`, lines 2712--2718, and
  Theorem on lines 2721--2723): `iUnion_bruhatCellNat_obj_eq_ySubfunctor_obj_of_isField`,
  `coversOnFields_bruhatCellNat_ySubfunctor`, `isSheafDisjoint_bruhatCellNat`,
  `iUnion_bruhatCellNat_obj_eq_bruhatClosureNat_obj_of_isField`,
  `coversOnFields_bruhatCellNat_bruhatClosureNat`,
  `bruhatClosureNat_covered_by_disjoint_bruhatCellNat`.
* **Schubert subfunctors $\overline{\mathrm{sh}(B \sigma B) / B}$ in $\mathrm{GL}_{\mathbb{N}}/B$**
  (Subsection 10.1, lines 2730--2752): `naiveQuotientCellNat_le_schubertQuotientCellNat`,
  `naiveQuotientCellNat_obj_eq_schubertQuotientCellNat_obj_of_isField`,
  `schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE`, `schubertSubfunctorNat_mono`,
  `schubertQuotientCellNat_le_schubertSubfunctorNat_iff`,
  `iUnion_naiveQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField`,
  `coversOnFields_naiveQuotientCellNat_yQuotientSubfunctor`,
  `iUnion_schubertQuotientCellNat_obj_eq_schubertSubfunctorNat_obj_of_isField`,
  `coversOnFields_schubertQuotientCellNat_schubertSubfunctorNat`,
  `schubertSubfunctorNat_covered_by_disjoint_schubertQuotientCellNat`.
* **Intended-domain non-vacuity over $k = \mathbb{Z}$**:
  `schubertClosure_int_infiniteSupportPerm_nonvacuity`.

## Source correspondence

* Proposition `\label{prop: minors vs wedge}` (lines 2703--2709) is proved in
  `Papers.arxiv_2112_00327.Schubert.Minors`
  (`LinearMap.finToNatMinor_eq_zero_iff_exteriorPower_map_eq_zero`), and Proposition
  `\label{ref: quotient of y subfunctor is closed}` (lines 2734--2737) is proved in
  `Papers.arxiv_2112_00327.Schubert.Determinantal` (`isClosedSubfunctor_yQuotientSubfunctor`).
* Subfunctor disjointness uses `CategoryTheory.Subfunctor.IsSheafDisjoint` (disjointness on all
  nontrivial $k$-algebras, matching Subsection 8.4).

## Formalization Notes

None beyond the Subsection 8.4 zero-ring disjointness convention and the Section 10 line 2654
submatrix-interval swap already recorded in `Bruhat.Functorial` and `Schubert.Determinantal`.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.AlgebraicGeometry

/-! ### 1. Pullback Compatibility of Sheaf-Disjointness and Field Coverings -/

namespace CategoryTheory.Subfunctor

universe u

/-- Pulling back sheaf-disjoint subfunctors along any morphism of $k$-functors preserves
`IsSheafDisjoint`. -/
theorem IsSheafDisjoint.preimage {k : Type u} [CommRing k] {X Y : CommAlgCat.{u} k ⥤ Type u}
    (f : X ⟶ Y) {U V : Subfunctor Y} (h : IsSheafDisjoint U V) :
    IsSheafDisjoint (U.preimage f) (V.preimage f) :=
  fun R hR ↦ Set.disjoint_left.mpr fun _ hxU hxV ↦ Set.disjoint_left.mp (h R hR) hxU hxV

/-- If a family of subfunctors $(V_a)$ satisfies $\bigcup_a V_a(K) = W(K)$ on every field
$k$-algebra $K$, then its pullback $(V_a \times_X W)_a$ satisfies `CoversOnFields` on $W$. -/
theorem coversOnFields_preimage_ι_of_iUnion_eq {k : Type u} [CommRing k]
    {X : CommAlgCat.{u} k ⥤ Type u} {W : Subfunctor X} {α : Type*} {V : α → Subfunctor X}
    (h : ∀ (K : CommAlgCat.{u} k), IsField (K : Type u) → (⋃ a, (V a).obj K) = W.obj K) :
    CoversOnFields (fun a ↦ (V a).preimage W.ι) := by
  intro K hK
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x.1 ∈ ⋃ a, (V a).obj K := (h K hK).symm ▸ x.2
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨a, ha⟩

/-- For a subfunctor $W \subseteq X$ and a family $V_a \subseteq W$, the pulled-back family
$(V_a \times_X W)_a$ satisfies `CoversOnFields` on $W$ if and only if $\bigcup_a V_a(K) = W(K)$ on
every field $k$-algebra $K$. -/
theorem coversOnFields_preimage_ι_iff {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u}
    {W : Subfunctor X} {α : Type*} {V : α → Subfunctor X} (hVW : ∀ a, V a ≤ W) :
    CoversOnFields (fun a ↦ (V a).preimage W.ι) ↔
      ∀ (K : CommAlgCat.{u} k), IsField (K : Type u) → (⋃ a, (V a).obj K) = W.obj K := by
  refine ⟨fun h K hK ↦ le_antisymm (Set.iUnion_subset fun a ↦ hVW a K) fun x hxW ↦ ?_,
    coversOnFields_preimage_ι_of_iUnion_eq⟩
  have hmem : (⟨x, hxW⟩ : W.toFunctor.obj K) ∈ ⋃ a, ((V a).preimage W.ι).obj K :=
    (h K hK).symm ▸ Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hmem
  exact Set.mem_iUnion.mpr ⟨a, ha⟩

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry

universe u

/-! ### 2. Bruhat Characterization of Containment in $Y_\sigma$ and $\overline{B \sigma B}$ -/

section ContainmentCharacterization

variable (k : Type u) [CommRing k]

theorem bruhatCellNat_le_fppfBruhatCellNat (σ : _root_.Equiv.Perm ℕ) :
    bruhatCellNat k σ ≤ fppfBruhatCellNat k σ :=
  bruhatDoubleCosetSubfunctor_le_fppfBruhatDoubleCosetSubfunctor k OmegaPlusOne.{u}
    (permNatIdxEquiv.{u} σ)

/-- Pairwise sheaf-disjointness of distinct naive Bruhat double-coset subfunctors
$B \tau_1 B, B \tau_2 B \subseteq \mathrm{GL}_{\mathbb{N}}$. -/
theorem isSheafDisjoint_bruhatCellNat {τ₁ τ₂ : _root_.Equiv.Perm ℕ} (h : τ₁ ≠ τ₂) :
    CategoryTheory.Subfunctor.IsSheafDisjoint (bruhatCellNat k τ₁) (bruhatCellNat k τ₂) :=
  isSheafDisjoint_bruhatDoubleCosetSubfunctor k OmegaPlusOne.{u}
    (permNatIdxEquiv.{u}.injective.ne h)

/-- Pairwise sheaf-disjointness of distinct sheafified Bruhat double-coset subfunctors
$\mathrm{sh}(B \tau_1 B), \mathrm{sh}(B \tau_2 B) \subseteq \mathrm{GL}_{\mathbb{N}}$. -/
theorem isSheafDisjoint_fppfBruhatCellNat {τ₁ τ₂ : _root_.Equiv.Perm ℕ} (h : τ₁ ≠ τ₂) :
    CategoryTheory.Subfunctor.IsSheafDisjoint (fppfBruhatCellNat k τ₁) (fppfBruhatCellNat k τ₂) :=
  isSheafDisjoint_fppfBruhatDoubleCosetSubfunctor k OmegaPlusOne.{u}
    (permNatIdxEquiv.{u}.injective.ne h)

/-- Pairwise sheaf-disjointness of the pulled-back Bruhat cells $B \tau B$ inside
$\overline{B \sigma B}$. -/
theorem pairwise_isSheafDisjoint_bruhatCellNat_preimage_bruhatClosureNat
    (σ : _root_.Equiv.Perm ℕ) :
    Pairwise fun (τ₁ τ₂ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ }) ↦
      CategoryTheory.Subfunctor.IsSheafDisjoint
        ((bruhatCellNat k τ₁.1).preimage (bruhatClosureNat k σ).ι)
        ((bruhatCellNat k τ₂.1).preimage (bruhatClosureNat k σ).ι) :=
  fun _ _ hne ↦ (isSheafDisjoint_bruhatCellNat k (Subtype.coe_ne_coe.mpr hne)).preimage
    (bruhatClosureNat k σ).ι

variable [IsDomain k]

/-- **Proposition (`\label{prop: closed version of a schubert cell contains closure of the`
`schubert cell}`, `AG_Paper.tex`, lines 2693--2701)**: over an integral domain $k$,
$B \tau B \subseteq Y_\sigma \iff \tau \le \sigma$ in the infinite Bruhat order. -/
theorem bruhatCellNat_le_ySubfunctor_iff (σ τ : _root_.Equiv.Perm ℕ) :
    bruhatCellNat k τ ≤ ySubfunctor k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨bruhatLE_of_bruhatCellNat_le_ySubfunctor,
    fun hτσ ↦ (bruhatCellNat_le_bruhatClosureNat_of_bruhatLE k hτσ).trans
      (bruhatClosureNat_le_ySubfunctor k σ)⟩

/-- Sheafified variant of Proposition `\label{prop: closed version of a schubert cell contains`
`closure of the schubert cell}`: $\mathrm{sh}(B \tau B) \subseteq Y_\sigma \iff \tau \le \sigma$. -/
theorem fppfBruhatCellNat_le_ySubfunctor_iff (σ τ : _root_.Equiv.Perm ℕ) :
    fppfBruhatCellNat k τ ≤ ySubfunctor k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (bruhatCellNat_le_ySubfunctor_iff k σ τ).mp
      ((bruhatCellNat_le_fppfBruhatCellNat k τ).trans h),
    fun hτσ ↦ (fppfBruhatCellNat_le_bruhatClosureNat_of_bruhatLE k hτσ).trans
      (bruhatClosureNat_le_ySubfunctor k σ)⟩

/-- Closure variant of Proposition `\label{prop: closed version of a schubert cell contains`
`closure of the schubert cell}`: $\overline{B \tau B} \subseteq Y_\sigma \iff \tau \le \sigma$. -/
theorem bruhatClosureNat_le_ySubfunctor_iff (σ τ : _root_.Equiv.Perm ℕ) :
    bruhatClosureNat k τ ≤ ySubfunctor k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (bruhatCellNat_le_ySubfunctor_iff k σ τ).mp ((le_subfunctorClosure _).trans h),
    fun hτσ ↦ (bruhatClosureNat_mono k hτσ).trans (bruhatClosureNat_le_ySubfunctor k σ)⟩

/-- Over an integral domain $k$, $B \tau B \subseteq \overline{B \sigma B} \iff \tau \le \sigma$. -/
theorem bruhatCellNat_le_bruhatClosureNat_iff (σ τ : _root_.Equiv.Perm ℕ) :
    bruhatCellNat k τ ≤ bruhatClosureNat k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (bruhatCellNat_le_ySubfunctor_iff k σ τ).mp
      (h.trans (bruhatClosureNat_le_ySubfunctor k σ)),
    bruhatCellNat_le_bruhatClosureNat_of_bruhatLE k⟩

/-- Over an integral domain $k$, $\mathrm{sh}(B \tau B) \subseteq \overline{B \sigma B} \iff
\tau \le \sigma$. -/
theorem fppfBruhatCellNat_le_bruhatClosureNat_iff (σ τ : _root_.Equiv.Perm ℕ) :
    fppfBruhatCellNat k τ ≤ bruhatClosureNat k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (fppfBruhatCellNat_le_ySubfunctor_iff k σ τ).mp
      (h.trans (bruhatClosureNat_le_ySubfunctor k σ)),
    fppfBruhatCellNat_le_bruhatClosureNat_of_bruhatLE k⟩

/-- Over an integral domain $k$, $\overline{B \tau B} \subseteq \overline{B \sigma B} \iff
\tau \le \sigma$. -/
theorem bruhatClosureNat_le_bruhatClosureNat_iff (σ τ : _root_.Equiv.Perm ℕ) :
    bruhatClosureNat k τ ≤ bruhatClosureNat k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (bruhatClosureNat_le_ySubfunctor_iff k σ τ).mp
      (h.trans (bruhatClosureNat_le_ySubfunctor k σ)),
    bruhatClosureNat_mono k⟩

end ContainmentCharacterization

/-! ### 3. Field Coverings of $Y_\sigma$ and $\overline{B \sigma B}$ by Bruhat Double Cosets -/

section GeneralLinearClosureCovering

variable (k : Type u) [CommRing k] [IsDomain k]

/-- **Proposition (`\label{prop: y subfunctor is covered by schubert cells}`, `AG_Paper.tex`,
lines 2712--2718)**, ambient field-point form: for every field $k$-algebra $K$,
$Y_\sigma(K) = \bigcup_{\tau \le \sigma} (B \tau B)(K)$. -/
theorem iUnion_bruhatCellNat_obj_eq_ySubfunctor_obj_of_isField (σ : _root_.Equiv.Perm ℕ)
    (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
      (bruhatCellNat k τ.1).obj K) = (ySubfunctor k σ).obj K := by
  refine le_antisymm
    (Set.iUnion_subset fun τ ↦ (bruhatCellNat_le_ySubfunctor_iff k σ τ.1).mpr τ.2 K)
    fun g hg ↦ ?_
  let _ : Field K := hK.toField
  let g' : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} K)ˣ := g
  have hg_univ : g ∈ ⋃ w : _root_.Equiv.Perm NatIdx.{u},
      (bruhatDoubleCosetSubfunctor k OmegaPlusOne.{u} w).obj K :=
    (coversOnFields_bruhatDoubleCosetSubfunctor k OmegaPlusOne.{u} K hK).symm ▸ Set.mem_univ g
  obtain ⟨w, b, c, hgw⟩ := Set.mem_iUnion.mp hg_univ
  have hgw' : g' = b.1 * ColFiniteMatrix.permMatrix w * c.1 := hgw
  let τ : _root_.Equiv.Perm ℕ := permNatIdxEquiv.{u}.symm w
  have hw : permNatIdxEquiv.{u} τ = w := permNatIdxEquiv.{u}.apply_symm_apply w
  have hperm : (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) :
      (ColFiniteMatrix NatIdx.{u} NatIdx.{u} K)ˣ) =
      (b⁻¹ : upperTriangularSubgroup NatIdx.{u} K).1 * g' *
        (c⁻¹ : upperTriangularSubgroup NatIdx.{u} K).1 := by
    rw [hw, hgw', Subgroup.coe_inv, Subgroup.coe_inv]; group
  have hτ_mem : ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) ∈ (ySubfunctor k σ).obj K :=
    hperm ▸ mul_mem_ySubfunctor hg b⁻¹ c⁻¹
  have hg_cell : g ∈ (bruhatCellNat k τ).obj K := ⟨b, c, hw.symm ▸ hgw'⟩
  exact Set.mem_iUnion.mpr ⟨⟨τ, bruhatLE_of_permMatrix_mem_ySubfunctor hτ_mem⟩, hg_cell⟩

/-- **Proposition (`\label{prop: y subfunctor is covered by schubert cells}`, lines 2712--2718)**,
`CoversOnFields` form on `(ySubfunctor k σ).toFunctor`. -/
theorem coversOnFields_bruhatCellNat_ySubfunctor (σ : _root_.Equiv.Perm ℕ) :
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (bruhatCellNat k τ.1).preimage (ySubfunctor k σ).ι) :=
  CategoryTheory.Subfunctor.coversOnFields_preimage_ι_of_iUnion_eq
    (iUnion_bruhatCellNat_obj_eq_ySubfunctor_obj_of_isField k σ)

/-- **Theorem (`AG_Paper.tex`, lines 2721--2723)**, ambient field-point form: for every field
$k$-algebra $K$, $\overline{B \sigma B}(K) = \bigcup_{\tau \le \sigma} (B \tau B)(K)$. -/
theorem iUnion_bruhatCellNat_obj_eq_bruhatClosureNat_obj_of_isField (σ : _root_.Equiv.Perm ℕ)
    (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
      (bruhatCellNat k τ.1).obj K) = (bruhatClosureNat k σ).obj K :=
  le_antisymm
    (Set.iUnion_subset fun τ ↦ bruhatCellNat_le_bruhatClosureNat_of_bruhatLE k τ.2 K)
    ((bruhatClosureNat_le_ySubfunctor k σ K).trans
      (iUnion_bruhatCellNat_obj_eq_ySubfunctor_obj_of_isField k σ K hK).symm.subset)

/-- Over any field $k$-algebra $K$, $\overline{B \sigma B}(K) = Y_\sigma(K)$. -/
theorem bruhatClosureNat_obj_eq_ySubfunctor_obj_of_isField (σ : _root_.Equiv.Perm ℕ)
    (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (bruhatClosureNat k σ).obj K = (ySubfunctor k σ).obj K :=
  (iUnion_bruhatCellNat_obj_eq_bruhatClosureNat_obj_of_isField k σ K hK).symm.trans
    (iUnion_bruhatCellNat_obj_eq_ySubfunctor_obj_of_isField k σ K hK)

/-- **Theorem (`AG_Paper.tex`, lines 2721--2723)**, `CoversOnFields` form on
`(bruhatClosureNat k σ).toFunctor`. -/
theorem coversOnFields_bruhatCellNat_bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) :
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (bruhatCellNat k τ.1).preimage (bruhatClosureNat k σ).ι) :=
  CategoryTheory.Subfunctor.coversOnFields_preimage_ι_of_iUnion_eq
    (iUnion_bruhatCellNat_obj_eq_bruhatClosureNat_obj_of_isField k σ)

/-- **Theorem (`AG_Paper.tex`, lines 2721--2723)**: over an integral domain $k$, for every
$\sigma \in \mathrm{Perm}(\mathbb{N})$, the closure $\overline{B \sigma B}$ contains and is covered
on fields by the pairwise sheaf-disjoint subfunctors $\{ B \tau B \mid \tau \le \sigma \}$. -/
theorem bruhatClosureNat_covered_by_disjoint_bruhatCellNat (σ : _root_.Equiv.Perm ℕ) :
    (∀ τ : _root_.Equiv.Perm ℕ, Equiv.Perm.BruhatLE τ σ →
      bruhatCellNat k τ ≤ bruhatClosureNat k σ) ∧
    (Pairwise fun (τ₁ τ₂ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ }) ↦
      CategoryTheory.Subfunctor.IsSheafDisjoint (bruhatCellNat k τ₁.1) (bruhatCellNat k τ₂.1)) ∧
    (Pairwise fun (τ₁ τ₂ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ }) ↦
      CategoryTheory.Subfunctor.IsSheafDisjoint
        ((bruhatCellNat k τ₁.1).preimage (bruhatClosureNat k σ).ι)
        ((bruhatCellNat k τ₂.1).preimage (bruhatClosureNat k σ).ι)) ∧
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (bruhatCellNat k τ.1).preimage (bruhatClosureNat k σ).ι) ∧
    (∀ (K : CommAlgCat.{u} k), IsField (K : Type u) →
      (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
        (bruhatCellNat k τ.1).obj K) = (bruhatClosureNat k σ).obj K) :=
  ⟨fun _ hτσ ↦ bruhatCellNat_le_bruhatClosureNat_of_bruhatLE k hτσ,
    fun _ _ hne ↦ isSheafDisjoint_bruhatCellNat k (Subtype.coe_ne_coe.mpr hne),
    pairwise_isSheafDisjoint_bruhatCellNat_preimage_bruhatClosureNat k σ,
    coversOnFields_bruhatCellNat_bruhatClosureNat k σ,
    iUnion_bruhatCellNat_obj_eq_bruhatClosureNat_obj_of_isField k σ⟩

end GeneralLinearClosureCovering

/-! ### 4. Subsection 10.1: Schubert Subfunctors in the Quotient $\mathrm{GL}_{\mathbb{N}} / B$ -/

section QuotientClosureCovering

section GeneralCommRing

variable (k : Type u) [CommRing k]

@[grind =] theorem glNatQuotientMap_app_val (R : CommAlgCat.{u} k)
    (g : (glNatFunctor k).obj R) :
    ((glNatQuotientMap k).app R g).1 =
      (glFlagAction k OmegaPlusOne.{u}).smul g
        (basePoint (flagFunctor k OmegaPlusOne.{u})
          (standardFlagBasePoint k OmegaPlusOne.{u}) R) := rfl

/-- The naive quotient cell $(B \tau B) / B \subseteq \mathcal{F}_{\omega + 1}$ coincides with the
pullback of the naive Schubert cell $B \tau E \subseteq \mathrm{Fl}_{\omega + 1}$ to
$\mathcal{F}_{\omega + 1}$. -/
theorem naiveQuotientCellNat_eq_preimage_naiveSchubertCellSubfunctor
    (τ : _root_.Equiv.Perm ℕ) :
    naiveQuotientCellNat k τ =
      (naiveSchubertCellSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} τ)).preimage
        (flagOrbitNat k).ι := by
  refine Subfunctor.ext <| funext fun R ↦ Set.ext fun y ↦ ?_
  change (∃ g : (bruhatCellNat k τ).toFunctor.obj R, (glNatQuotientMap k).app R g.1 = y) ↔
    y.1 ∈ (naiveSchubertCellSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} τ)).obj R
  rw [mem_naiveSchubertCellSubfunctor_iff]
  refine ⟨fun ⟨⟨g, b, c, hbc⟩, hy⟩ ↦ ⟨b, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · have hyval : ((glNatQuotientMap k).app R g).1 = y.1 := congrArg Subtype.val hy
    rw [glNatQuotientMap_app_val, basePoint_standardFlagBasePoint] at hyval
    change ColFiniteMatrix.toLinearEquiv g • standardIFlag R OmegaPlusOne.{u} = _ at hyval
    rw [← hyval, hbc, map_mul, map_mul, mul_smul, mul_smul,
      toLinearEquiv_smul_standardIFlag_eq_iff.mpr c.2]
  · let g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ :=
      b.1 * ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) * 1
    refine ⟨⟨g, b, 1, rfl⟩, Subtype.ext ?_⟩
    rw [glNatQuotientMap_app_val, basePoint_standardFlagBasePoint]
    change ColFiniteMatrix.toLinearEquiv g • standardIFlag R OmegaPlusOne.{u} = _
    dsimp only [g]; rw [map_mul, map_mul, mul_smul, mul_smul, map_one, one_smul]; exact hb

/-- Every naive quotient cell $(B \tau B) / B$ is contained in $\mathrm{sh}(B \tau B) / B$. -/
theorem naiveQuotientCellNat_le_schubertQuotientCellNat (τ : _root_.Equiv.Perm ℕ) :
    naiveQuotientCellNat k τ ≤ schubertQuotientCellNat k τ := by
  rw [naiveQuotientCellNat_eq_preimage_naiveSchubertCellSubfunctor, schubertQuotientCellNat_def]
  exact fun R _ hy ↦
    naiveSchubertCellSubfunctor_le_schubertCellSubfunctor k OmegaPlusOne.{u}
      (permNatIdxEquiv.{u} τ) R hy

/-- Over any field $k$-algebra $K$, $(B \tau B / B)(K) = (\mathrm{sh}(B \tau B) / B)(K)$. -/
theorem naiveQuotientCellNat_obj_eq_schubertQuotientCellNat_obj_of_isField
    (τ : _root_.Equiv.Perm ℕ) (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (naiveQuotientCellNat k τ).obj K = (schubertQuotientCellNat k τ).obj K := by
  refine le_antisymm (naiveQuotientCellNat_le_schubertQuotientCellNat k τ K) fun y hy ↦ ?_
  let _ : Field K := hK.toField
  have hy_univ : y.1 ∈ ⋃ w : _root_.Equiv.Perm NatIdx.{u},
      (naiveSchubertCellSubfunctor k OmegaPlusOne.{u} w).obj K :=
    (coversOnFields_naiveSchubertCellSubfunctor k OmegaPlusOne.{u} K hK).symm ▸ Set.mem_univ y.1
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hy_univ
  have hw_eq : w = permNatIdxEquiv.{u} τ := by
    by_contra hne
    exact Set.disjoint_left.mp
      (isSheafDisjoint_schubertCellSubfunctor k OmegaPlusOne.{u} hne K inferInstance)
      (naiveSchubertCellSubfunctor_le_schubertCellSubfunctor k OmegaPlusOne.{u} w K hw) hy
  rw [naiveQuotientCellNat_eq_preimage_naiveSchubertCellSubfunctor]
  exact hw_eq ▸ hw

/-- Pairwise sheaf-disjointness of distinct naive quotient cells $(B \tau B) / B$. -/
theorem isSheafDisjoint_naiveQuotientCellNat {τ₁ τ₂ : _root_.Equiv.Perm ℕ} (h : τ₁ ≠ τ₂) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (naiveQuotientCellNat k τ₁) (naiveQuotientCellNat k τ₂) := by
  rw [naiveQuotientCellNat_eq_preimage_naiveSchubertCellSubfunctor,
    naiveQuotientCellNat_eq_preimage_naiveSchubertCellSubfunctor]
  exact (isSheafDisjoint_naiveSchubertCellSubfunctor k OmegaPlusOne.{u}
    (permNatIdxEquiv.{u}.injective.ne h)).preimage (flagOrbitNat k).ι

/-- Pairwise sheaf-disjointness of distinct quotient Schubert cells
$\mathrm{sh}(B \tau B) / B \subseteq \mathrm{GL}_{\mathbb{N}} / B$. -/
theorem isSheafDisjoint_schubertQuotientCellNat {τ₁ τ₂ : _root_.Equiv.Perm ℕ} (h : τ₁ ≠ τ₂) :
    CategoryTheory.Subfunctor.IsSheafDisjoint
      (schubertQuotientCellNat k τ₁) (schubertQuotientCellNat k τ₂) :=
  (isSheafDisjoint_schubertCellSubfunctor k OmegaPlusOne.{u}
    (permNatIdxEquiv.{u}.injective.ne h)).preimage (flagOrbitNat k).ι

/-- Pairwise sheaf-disjointness of the pulled-back quotient Schubert cells
$\mathrm{sh}(B \tau B) / B$ inside $\overline{\mathrm{sh}(B \sigma B) / B}$. -/
theorem pairwise_isSheafDisjoint_schubertQuotientCellNat_preimage_schubertSubfunctorNat
    (σ : _root_.Equiv.Perm ℕ) :
    Pairwise fun (τ₁ τ₂ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ }) ↦
      CategoryTheory.Subfunctor.IsSheafDisjoint
        ((schubertQuotientCellNat k τ₁.1).preimage (schubertSubfunctorNat k σ).ι)
        ((schubertQuotientCellNat k τ₂.1).preimage (schubertSubfunctorNat k σ).ι) :=
  fun _ _ hne ↦ (isSheafDisjoint_schubertQuotientCellNat k (Subtype.coe_ne_coe.mpr hne)).preimage
    (schubertSubfunctorNat k σ).ι

/-- Every Schubert subfunctor $\overline{\mathrm{sh}(B \sigma B) / B}$ is an fppf sheaf. -/
theorem isFppfSheaf_schubertSubfunctorNat (σ : _root_.Equiv.Perm ℕ) :
    IsFppfSheaf (schubertSubfunctorNat k σ).toFunctor :=
  (isClosedSubfunctor_subfunctorClosure (schubertQuotientCellNat k σ)).isFppfSheaf
    (isFppfSheaf_fppfStandardFlagOrbit k OmegaPlusOne.{u})

/-- Over nontrivial $k$, $(B \tau B) / B \subseteq Y_\sigma / B$ implies $\tau \le \sigma$. -/
theorem bruhatLE_of_naiveQuotientCellNat_le_yQuotientSubfunctor [Nontrivial k]
    {σ τ : _root_.Equiv.Perm ℕ} (hle : naiveQuotientCellNat k τ ≤ yQuotientSubfunctor k σ) :
    Equiv.Perm.BruhatLE τ σ := by
  let K₀ : CommAlgCat.{u} k := CommAlgCat.of k k
  let gτ : (glNatFunctor k).obj K₀ := ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ)
  have hgτ : gτ ∈ (bruhatCellNat k τ).obj K₀ :=
    permMatrix_mem_bruhatMatrixDoubleCoset k OmegaPlusOne.{u} (permNatIdxEquiv.{u} τ)
  have hquot : (glNatQuotientMap k).app K₀ gτ ∈ (yQuotientSubfunctor k σ).obj K₀ :=
    hle K₀ ⟨⟨gτ, hgτ⟩, rfl⟩
  exact bruhatLE_of_permMatrix_mem_ySubfunctor
    (mem_yQuotientSubfunctor_glNatQuotientMap_iff.mp hquot)

end GeneralCommRing

section IntegralDomain

variable (k : Type u) [CommRing k] [IsDomain k]

/-- **Quotient Bruhat containment (`AG_Paper.tex`, lines 2732--2733)**: over an integral domain $k$,
if $\tau \le \sigma$, then $\mathrm{sh}(B \tau B) / B \subseteq
\overline{\mathrm{sh}(B \sigma B) / B}$ inside $\mathrm{GL}_{\mathbb{N}} / B$. -/
theorem schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE
    {τ σ : _root_.Equiv.Perm ℕ} (hτσ : Equiv.Perm.BruhatLE τ σ) :
    schubertQuotientCellNat k τ ≤ schubertSubfunctorNat k σ := by
  refine le_sInf fun X ⟨hσX, hXclosed⟩ ↦ ?_
  have hBσ : bruhatCellNat k σ ≤ X.preimage (glNatQuotientMap k) := fun R g hg ↦
    hσX R (naiveQuotientCellNat_le_schubertQuotientCellNat k σ R ⟨⟨g, hg⟩, rfl⟩)
  have hfppf_le : fppfBruhatCellNat k τ ≤ X.preimage (glNatQuotientMap k) :=
    (fppfBruhatCellNat_le_bruhatClosureNat_of_bruhatLE k hτσ).trans
      (subfunctorClosure_minimal hBσ (hXclosed.preimage (glNatQuotientMap k)))
  have hsh_le : schubertQuotientCellNat k τ ≤ fppfSheafifySubfunctor X := fun R y hy ↦ by
    have hy_sub : y.1 ∈ ((glFlagAction k OmegaPlusOne.{u}).fppfSuborbit
        (standardFlagBasePoint k OmegaPlusOne.{u}) (fppfBruhatCellNat k τ)).obj R := by
      rwa [fppfBruhatCellNat_def,
        fppfSuborbit_fppfBruhatDoubleCosetSubfunctor_eq_schubertCellSubfunctor]
    rw [KGroupAction.mem_fppfSuborbit_iff] at hy_sub
    obtain ⟨S, φ, hφ, z, hz, hyS⟩ := hy_sub
    have hmap_eq : (flagOrbitNat k).toFunctor.map φ y = (glNatQuotientMap k).app S z :=
      Subtype.ext hyS
    exact ⟨S, φ, hφ, hmap_eq ▸ hfppf_le S hz⟩
  rwa [hXclosed.fppfSheafifySubfunctor_eq_self] at hsh_le

/-- Monotonicity of Schubert subfunctors $\sigma \mapsto \overline{\mathrm{sh}(B \sigma B) / B}$
under `Equiv.Perm.BruhatLE`. -/
theorem schubertSubfunctorNat_mono {τ σ : _root_.Equiv.Perm ℕ} (hτσ : Equiv.Perm.BruhatLE τ σ) :
    schubertSubfunctorNat k τ ≤ schubertSubfunctorNat k σ :=
  subfunctorClosure_minimal (schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE k hτσ)
    (isClosedSubfunctor_subfunctorClosure _)

/-- Over an integral domain $k$, $(B \tau B) / B \subseteq Y_\sigma / B \iff \tau \le \sigma$. -/
theorem naiveQuotientCellNat_le_yQuotientSubfunctor_iff (σ τ : _root_.Equiv.Perm ℕ) :
    naiveQuotientCellNat k τ ≤ yQuotientSubfunctor k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨bruhatLE_of_naiveQuotientCellNat_le_yQuotientSubfunctor k, fun hτσ ↦
    (naiveQuotientCellNat_le_schubertQuotientCellNat k τ).trans
      ((schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE k hτσ).trans
        (schubertSubfunctorNat_le_yQuotientSubfunctor k σ))⟩

/-- Over an integral domain $k$, $\mathrm{sh}(B \tau B) / B \subseteq Y_\sigma / B \iff
\tau \le \sigma$. -/
theorem schubertQuotientCellNat_le_yQuotientSubfunctor_iff (σ τ : _root_.Equiv.Perm ℕ) :
    schubertQuotientCellNat k τ ≤ yQuotientSubfunctor k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ bruhatLE_of_naiveQuotientCellNat_le_yQuotientSubfunctor k
      ((naiveQuotientCellNat_le_schubertQuotientCellNat k τ).trans h),
    fun hτσ ↦ (schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE k hτσ).trans
      (schubertSubfunctorNat_le_yQuotientSubfunctor k σ)⟩

/-- Over an integral domain $k$, $\mathrm{sh}(B \tau B) / B \subseteq
\overline{\mathrm{sh}(B \sigma B) / B} \iff \tau \le \sigma$. -/
theorem schubertQuotientCellNat_le_schubertSubfunctorNat_iff (σ τ : _root_.Equiv.Perm ℕ) :
    schubertQuotientCellNat k τ ≤ schubertSubfunctorNat k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (schubertQuotientCellNat_le_yQuotientSubfunctor_iff k σ τ).mp
      (h.trans (schubertSubfunctorNat_le_yQuotientSubfunctor k σ)),
    schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE k⟩

/-- Over an integral domain $k$, $\overline{\mathrm{sh}(B \tau B) / B} \subseteq
\overline{\mathrm{sh}(B \sigma B) / B} \iff \tau \le \sigma$. -/
theorem schubertSubfunctorNat_le_schubertSubfunctorNat_iff (σ τ : _root_.Equiv.Perm ℕ) :
    schubertSubfunctorNat k τ ≤ schubertSubfunctorNat k σ ↔ Equiv.Perm.BruhatLE τ σ :=
  ⟨fun h ↦ (schubertQuotientCellNat_le_schubertSubfunctorNat_iff k σ τ).mp
      ((le_subfunctorClosure _).trans h),
    schubertSubfunctorNat_mono k⟩

/-- **Proposition (`AG_Paper.tex`, lines 2742--2744)**, ambient field-point form: for every field
$k$-algebra $K$, $(Y_\sigma / B)(K) = \bigcup_{\tau \le \sigma} (B \tau B / B)(K)$. -/
theorem iUnion_naiveQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField
    (σ : _root_.Equiv.Perm ℕ) (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
      (naiveQuotientCellNat k τ.1).obj K) = (yQuotientSubfunctor k σ).obj K := by
  refine le_antisymm
    (Set.iUnion_subset fun τ ↦ (naiveQuotientCellNat_le_yQuotientSubfunctor_iff k σ τ.1).mpr τ.2 K)
    fun y hy ↦ ?_
  let _ : Field K := hK.toField
  have hfree : (y.1 : Module.IFlag K (NatIdx.{u} →₀ K) OmegaPlusOne.{u}).IsSuccessivelyFree :=
    isSuccessivelyFree_of_field y.1
  obtain ⟨g, hg_orb⟩ := (mem_range_orbitMap_standardFlagBasePoint_iff k OmegaPlusOne.{u}).mpr hfree
  have hg_quot : (glNatQuotientMap k).app K g = y := Subtype.ext hg_orb
  have hg_y : g ∈ (ySubfunctor k σ).obj K :=
    mem_yQuotientSubfunctor_glNatQuotientMap_iff.mp (hg_quot.symm ▸ hy)
  have hg_union : g ∈ ⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
      (bruhatCellNat k τ.1).obj K :=
    (iUnion_bruhatCellNat_obj_eq_ySubfunctor_obj_of_isField k σ K hK).symm ▸ hg_y
  obtain ⟨τ, hgτ⟩ := Set.mem_iUnion.mp hg_union
  exact Set.mem_iUnion.mpr ⟨τ, ⟨⟨g, hgτ⟩, hg_quot⟩⟩

/-- **Proposition (`AG_Paper.tex`, lines 2742--2744)**, `CoversOnFields` form on
`(yQuotientSubfunctor k σ).toFunctor`. -/
theorem coversOnFields_naiveQuotientCellNat_yQuotientSubfunctor (σ : _root_.Equiv.Perm ℕ) :
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (naiveQuotientCellNat k τ.1).preimage (yQuotientSubfunctor k σ).ι) :=
  CategoryTheory.Subfunctor.coversOnFields_preimage_ι_of_iUnion_eq
    (iUnion_naiveQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField k σ)

/-- Ambient field-point covering of $Y_\sigma / B$ by $\mathrm{sh}(B \tau B) / B$ for
$\tau \le \sigma$. -/
theorem iUnion_schubertQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField
    (σ : _root_.Equiv.Perm ℕ) (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
      (schubertQuotientCellNat k τ.1).obj K) = (yQuotientSubfunctor k σ).obj K :=
  le_antisymm
    (Set.iUnion_subset fun τ ↦
      (schubertQuotientCellNat_le_yQuotientSubfunctor_iff k σ τ.1).mpr τ.2 K)
    ((iUnion_naiveQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField k σ K hK).symm.subset
      |>.trans (Set.iUnion_mono fun τ ↦ naiveQuotientCellNat_le_schubertQuotientCellNat k τ.1 K))

/-- `CoversOnFields` covering of $Y_\sigma / B$ by $\mathrm{sh}(B \tau B) / B$ for
$\tau \le \sigma$. -/
theorem coversOnFields_schubertQuotientCellNat_yQuotientSubfunctor (σ : _root_.Equiv.Perm ℕ) :
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (schubertQuotientCellNat k τ.1).preimage (yQuotientSubfunctor k σ).ι) :=
  CategoryTheory.Subfunctor.coversOnFields_preimage_ι_of_iUnion_eq
    (iUnion_schubertQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField k σ)

/-- **Theorem (`AG_Paper.tex`, lines 2749--2751)**, ambient field-point form: for every field
$k$-algebra $K$, $\overline{\mathrm{sh}(B \sigma B) / B}(K) =
\bigcup_{\tau \le \sigma} (\mathrm{sh}(B \tau B) / B)(K)$. -/
theorem iUnion_schubertQuotientCellNat_obj_eq_schubertSubfunctorNat_obj_of_isField
    (σ : _root_.Equiv.Perm ℕ) (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
      (schubertQuotientCellNat k τ.1).obj K) = (schubertSubfunctorNat k σ).obj K :=
  le_antisymm
    (Set.iUnion_subset fun τ ↦ schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE k τ.2 K)
    ((schubertSubfunctorNat_le_yQuotientSubfunctor k σ K).trans
      (iUnion_schubertQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField
        k σ K hK).symm.subset)

/-- Over any field $k$-algebra $K$, $\overline{\mathrm{sh}(B \sigma B) / B}(K) =
(Y_\sigma / B)(K)$. -/
theorem schubertSubfunctorNat_obj_eq_yQuotientSubfunctor_obj_of_isField
    (σ : _root_.Equiv.Perm ℕ) (K : CommAlgCat.{u} k) (hK : IsField (K : Type u)) :
    (schubertSubfunctorNat k σ).obj K = (yQuotientSubfunctor k σ).obj K :=
  (iUnion_schubertQuotientCellNat_obj_eq_schubertSubfunctorNat_obj_of_isField k σ K hK).symm.trans
    (iUnion_schubertQuotientCellNat_obj_eq_yQuotientSubfunctor_obj_of_isField k σ K hK)

/-- **Theorem (`AG_Paper.tex`, lines 2749--2751)**, `CoversOnFields` form on
`(schubertSubfunctorNat k σ).toFunctor`. -/
theorem coversOnFields_schubertQuotientCellNat_schubertSubfunctorNat (σ : _root_.Equiv.Perm ℕ) :
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (schubertQuotientCellNat k τ.1).preimage (schubertSubfunctorNat k σ).ι) :=
  CategoryTheory.Subfunctor.coversOnFields_preimage_ι_of_iUnion_eq
    (iUnion_schubertQuotientCellNat_obj_eq_schubertSubfunctorNat_obj_of_isField k σ)

/-- **Theorem (`AG_Paper.tex`, lines 2749--2751)**: over an integral domain $k$, for every
$\sigma \in \mathrm{Perm}(\mathbb{N})$, the Schubert subfunctor
$\overline{\mathrm{sh}(B \sigma B) / B} \subseteq \mathrm{GL}_{\mathbb{N}} / B$ contains and is
covered on fields by the pairwise sheaf-disjoint subfunctors
$\{ \mathrm{sh}(B \tau B) / B \mid \tau \le \sigma \}$. -/
theorem schubertSubfunctorNat_covered_by_disjoint_schubertQuotientCellNat
    (σ : _root_.Equiv.Perm ℕ) :
    (∀ τ : _root_.Equiv.Perm ℕ, Equiv.Perm.BruhatLE τ σ →
      schubertQuotientCellNat k τ ≤ schubertSubfunctorNat k σ) ∧
    (Pairwise fun (τ₁ τ₂ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ }) ↦
      CategoryTheory.Subfunctor.IsSheafDisjoint
        (schubertQuotientCellNat k τ₁.1) (schubertQuotientCellNat k τ₂.1)) ∧
    (Pairwise fun (τ₁ τ₂ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ }) ↦
      CategoryTheory.Subfunctor.IsSheafDisjoint
        ((schubertQuotientCellNat k τ₁.1).preimage (schubertSubfunctorNat k σ).ι)
        ((schubertQuotientCellNat k τ₂.1).preimage (schubertSubfunctorNat k σ).ι)) ∧
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ } ↦
        (schubertQuotientCellNat k τ.1).preimage (schubertSubfunctorNat k σ).ι) ∧
    (∀ (K : CommAlgCat.{u} k), IsField (K : Type u) →
      (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ σ },
        (schubertQuotientCellNat k τ.1).obj K) = (schubertSubfunctorNat k σ).obj K) :=
  ⟨fun _ hτσ ↦ schubertQuotientCellNat_le_schubertSubfunctorNat_of_bruhatLE k hτσ,
    fun _ _ hne ↦ isSheafDisjoint_schubertQuotientCellNat k (Subtype.coe_ne_coe.mpr hne),
    pairwise_isSheafDisjoint_schubertQuotientCellNat_preimage_schubertSubfunctorNat k σ,
    coversOnFields_schubertQuotientCellNat_schubertSubfunctorNat k σ,
    iUnion_schubertQuotientCellNat_obj_eq_schubertSubfunctorNat_obj_of_isField k σ⟩

end IntegralDomain

end QuotientClosureCovering

/-! ### 5. Intended-Domain Non-Vacuity over $k = \mathbb{Z}$ at `infiniteSupportPerm` -/

section IntendedDomainNonVacuity

/-- Concrete intended-domain non-vacuity witness for Section 10 over the non-field integral domain
$k = \mathbb{Z}$ and the fixed-point-free permutation $\rho = \mathrm{infiniteSupportPerm} \in
\mathrm{Perm}(\mathbb{N})$ (which satisfies $1 < \rho$ in Bruhat order with infinite support and no
finite transposition chain to $1$): both $\overline{B \rho B} \subseteq \mathrm{GL}_{\mathbb{N}}$
and $\overline{\mathrm{sh}(B \rho B) / B} \subseteq \mathrm{GL}_{\mathbb{N}} / B$ are closed fppf
sheaves (with $\overline{B \rho B}$ affinely representable), strictly contain $\overline{B 1 B}$ and
$\overline{\mathrm{sh}(B 1 B) / B}$, contain nonempty disjoint cells at $1$ and $\rho$ over both
$\mathbb{Z}$ and $\mathbb{Q}$, and satisfy their field-covering theorems on $\mathbb{Q}$ and all
field $\mathbb{Z}$-algebras. -/
theorem schubertClosure_int_infiniteSupportPerm_nonvacuity :
    let ρ := Equiv.Perm.infiniteSupportPerm
    let ZAlg : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ
    let QAlg : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℚ
    ¬ IsField ℤ ∧
    Equiv.Perm.BruhatLT 1 ρ ∧
    { n : ℕ | ρ n ≠ n }.Infinite ∧
    (¬ ∃ (n : ℕ) (p q : Fin n → ℕ), Equiv.Perm.mulSwapFin ρ p q (Fin.last n) = 1) ∧
    IsAffineRepresentable (bruhatClosureNat ℤ ρ).toFunctor ∧
    IsClosedSubfunctor (bruhatClosureNat ℤ ρ) ∧
    IsClosedSubfunctor (schubertSubfunctorNat ℤ ρ) ∧
    IsFppfSheaf (schubertSubfunctorNat ℤ ρ).toFunctor ∧
    bruhatClosureNat ℤ 1 < bruhatClosureNat ℤ ρ ∧
    schubertSubfunctorNat ℤ 1 < schubertSubfunctorNat ℤ ρ ∧
    ((bruhatCellNat ℤ 1).obj ZAlg).Nonempty ∧
    ((bruhatCellNat ℤ ρ).obj ZAlg).Nonempty ∧
    Disjoint ((bruhatCellNat ℤ 1).obj ZAlg) ((bruhatCellNat ℤ ρ).obj ZAlg) ∧
    Disjoint ((bruhatCellNat ℤ 1).obj QAlg) ((bruhatCellNat ℤ ρ).obj QAlg) ∧
    ((schubertQuotientCellNat ℤ 1).obj ZAlg).Nonempty ∧
    ((schubertQuotientCellNat ℤ ρ).obj ZAlg).Nonempty ∧
    Disjoint ((schubertQuotientCellNat ℤ 1).obj ZAlg)
      ((schubertQuotientCellNat ℤ ρ).obj ZAlg) ∧
    Disjoint ((schubertQuotientCellNat ℤ 1).obj QAlg)
      ((schubertQuotientCellNat ℤ ρ).obj QAlg) ∧
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ ρ },
      (bruhatCellNat ℤ τ.1).obj QAlg) = (bruhatClosureNat ℤ ρ).obj QAlg ∧
    (⋃ τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ ρ },
      (schubertQuotientCellNat ℤ τ.1).obj QAlg) = (schubertSubfunctorNat ℤ ρ).obj QAlg ∧
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ ρ } ↦
        (bruhatCellNat ℤ τ.1).preimage (bruhatClosureNat ℤ ρ).ι) ∧
    CategoryTheory.Subfunctor.CoversOnFields
      (fun τ : { τ : _root_.Equiv.Perm ℕ // Equiv.Perm.BruhatLE τ ρ } ↦
        (schubertQuotientCellNat ℤ τ.1).preimage (schubertSubfunctorNat ℤ ρ).ι) := by
  let ρ := Equiv.Perm.infiniteSupportPerm
  let ZAlg : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ
  let QAlg : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℚ
  have hlt : Equiv.Perm.BruhatLT 1 ρ := Equiv.Perm.one_bruhatLT_infiniteSupportPerm
  have hnotLE : ¬ Equiv.Perm.BruhatLE ρ 1 :=
    fun h ↦ hlt.ne (Equiv.Perm.bruhatLE_one_iff.mp h).symm
  have hnotFieldZ : ¬ IsField ℤ := fun h ↦ by
    obtain ⟨u, hu⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0); omega
  have hFieldQ : IsField (QAlg : Type 0) := Field.toIsField ℚ
  have h1_mem : (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{0} 1) : (glNatFunctor ℤ).obj ZAlg) ∈
      (bruhatCellNat ℤ 1).obj ZAlg :=
    permMatrix_mem_bruhatMatrixDoubleCoset ℤ OmegaPlusOne.{0} _
  have hρ_mem : (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{0} ρ) : (glNatFunctor ℤ).obj ZAlg) ∈
      (bruhatCellNat ℤ ρ).obj ZAlg :=
    permMatrix_mem_bruhatMatrixDoubleCoset ℤ OmegaPlusOne.{0} _
  refine ⟨hnotFieldZ, hlt, Equiv.Perm.infinite_support_infiniteSupportPerm,
    Equiv.Perm.not_exists_mulSwapFin_infiniteSupportPerm_eq_one,
    isAffineRepresentable_bruhatClosureNat ℤ ρ,
    isClosedSubfunctor_subfunctorClosure _,
    isClosedSubfunctor_subfunctorClosure _,
    isFppfSheaf_schubertSubfunctorNat ℤ ρ,
    lt_of_le_not_ge (bruhatClosureNat_mono ℤ hlt.bruhatLE)
      (mt (bruhatClosureNat_le_bruhatClosureNat_iff ℤ 1 ρ).mp hnotLE),
    lt_of_le_not_ge (schubertSubfunctorNat_mono ℤ hlt.bruhatLE)
      (mt (schubertSubfunctorNat_le_schubertSubfunctorNat_iff ℤ 1 ρ).mp hnotLE),
    ⟨_, h1_mem⟩, ⟨_, hρ_mem⟩,
    isSheafDisjoint_bruhatCellNat ℤ hlt.ne ZAlg inferInstance,
    isSheafDisjoint_bruhatCellNat ℤ hlt.ne QAlg inferInstance,
    ⟨(glNatQuotientMap ℤ).app ZAlg _,
      naiveQuotientCellNat_le_schubertQuotientCellNat ℤ 1 ZAlg ⟨⟨_, h1_mem⟩, rfl⟩⟩,
    ⟨(glNatQuotientMap ℤ).app ZAlg _,
      naiveQuotientCellNat_le_schubertQuotientCellNat ℤ ρ ZAlg ⟨⟨_, hρ_mem⟩, rfl⟩⟩,
    isSheafDisjoint_schubertQuotientCellNat ℤ hlt.ne ZAlg inferInstance,
    isSheafDisjoint_schubertQuotientCellNat ℤ hlt.ne QAlg inferInstance,
    iUnion_bruhatCellNat_obj_eq_bruhatClosureNat_obj_of_isField ℤ ρ QAlg hFieldQ,
    iUnion_schubertQuotientCellNat_obj_eq_schubertSubfunctorNat_obj_of_isField ℤ ρ QAlg hFieldQ,
    coversOnFields_bruhatCellNat_bruhatClosureNat ℤ ρ,
    coversOnFields_schubertQuotientCellNat_schubertSubfunctorNat ℤ ρ⟩

end IntendedDomainNonVacuity

end AlgebraicGeometry

end Papers.arxiv_2112_00327
