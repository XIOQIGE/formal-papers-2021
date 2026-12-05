module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo Ochs, "Each closure operator induces
a topology and vice-versa ("version for children")", arXiv:2107.11301v1,
https://arxiv.org/abs/2107.11301. Original paper copyright (c) 2021 Eduardo Ochs, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Order.PFilter
public import Papers.arxiv_2107_11301.PosetClassifier

/-!
# Canonical Topology $J_{\mathrm{can}}$, Grothendieck Subfunctors $J \subseteq \Omega$, and Filters

This module formalizes Subsections 4.6–4.8 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`), together with the concrete `LittleN` benchmark calculations:

1. **Canonical Grothendieck topology $J_{\mathrm{can}}$ on $\mathsf{Opens}(X)$ (Section 4.6)**:
   defines `OpensCanonical.sieveCovers` and `OpensCanonical.sieveRCovers`, proves
   $\mathsf{hasmax}_{J_{\mathrm{can}}}$, $\mathsf{stab}_{J_{\mathrm{can}}}$, and
   $\mathsf{trans}_{J_{\mathrm{can}}}$, and establishes exact equivalence with Mathlib's
   `_root_.Opens.grothendieckTopology X`.
2. **Grothendieck subfunctors $J \subseteq \Omega$ and filter theorem (Sections 4.7–4.8)**:
   defines `PosetGrothendieckSubfunctor D` with `1_⊤ ≤ J ≤ Ω`, $\mathsf{hasmax}_J$,
   $\mathsf{stab}_J$, and $\mathsf{trans}_J$, builds the canonical isomorphism
   `PosetGrothendieckSubfunctor.orderIsoGrothendieckTopology D :
   PosetGrothendieckSubfunctor D ≃o GrothendieckTopology D`, proves Theorem 4.8.1 that every fiber
   `J(u)` is an order filter (`juPFilter J u : Order.PFilter (Set.Iic (LowerSet.Iic u))`), and
   proves principality $\bigwedge J(u) \in J(u)$ when `[Finite D]`.
3. **Concrete `LittleN` benchmarks**: checks $|H| = 8$, $|\Omega(2\underline{\;})| = 5$,
   $\Omega(2\underline{\;} \to 1\underline{\;})(11) = 10$,
   $\chi_A(2 \in B(2\underline{\;})) = 11$, and $\bigwedge J(2\underline{\;}) = 10$,
   $\bigwedge J(\underline{\;}2) = 00$, $\bigwedge J(1\underline{\;}) = 10$,
   $\bigwedge J(\underline{\;}1) = 00$ with $1_\top < J < \Omega$.

## Main declarations

- `Papers.arxiv_2107_11301.OpensCanonical.sieveCovers`,
  `Papers.arxiv_2107_11301.OpensCanonical.sieveRCovers`,
  `Papers.arxiv_2107_11301.OpensCanonical.sieveCovers_hasmax`,
  `Papers.arxiv_2107_11301.OpensCanonical.sieveCovers_stab`,
  `Papers.arxiv_2107_11301.OpensCanonical.sieveCovers_trans`,
  `Papers.arxiv_2107_11301.OpensCanonical.mem_grothendieckTopology_iff_sieveCovers`
- `Papers.arxiv_2107_11301.PosetGrothendieckSubfunctor`,
  `Papers.arxiv_2107_11301.PosetGrothendieckSubfunctor.orderIsoGrothendieckTopology`,
  `Papers.arxiv_2107_11301.PosetGrothendieckSubfunctor.isPFilter_obj`,
  `Papers.arxiv_2107_11301.PosetGrothendieckSubfunctor.juPFilter`,
  `Papers.arxiv_2107_11301.PosetGrothendieckSubfunctor.juPFilter_eq_principal_sInf`
- `Papers.arxiv_2107_11301.LittleN`,
  `Papers.arxiv_2107_11301.LittleN.card_lowerSet`,
  `Papers.arxiv_2107_11301.LittleN.posetChi_littleNA_L2_b2`,
  `Papers.arxiv_2107_11301.LittleN.exampleTopology`,
  `Papers.arxiv_2107_11301.LittleN.truth_lt_exampleTopology_lt_top`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - §4.6 (`\label{SetD-Jcan}`, lines 3419–3504) & §4.7 (`\label{SetD-J}`, lines 3517–3610):
    `OpensCanonical.*`, `PosetGrothendieckSubfunctor`, `orderIsoGrothendieckTopology`.
  - §4.8 (`\label{SetD-Ju-filter}`, Theorem 4.8.1 `\label{thm:every-Ju-is-a-filter}`,
    lines 3625–3794): `isPFilter_obj`, `juPFilter`, `juPFilter_eq_principal_sInf`, `LittleN.*`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory ConcreteCategory Limits Opposite

universe u

/-! ### 1. Canonical Grothendieck Topology $J_{\mathrm{can}}$ on $\mathsf{Opens}(X)$ (§4.6) -/

namespace OpensCanonical

section CanonicalTopology

variable {X : Type u} [TopologicalSpace X]

/-- Canonical covering predicate on `TopologicalSpace.Opens X`: `S : Set.Iic (LowerSet.Iic U)`
covers `U` iff `sSup (S.1 : Set (TopologicalSpace.Opens X)) = U` ($\bigcup \mathcal{S} = U$). -/
def sieveCovers (U : TopologicalSpace.Opens X)
    (S : Set.Iic (LowerSet.Iic U)) : Prop :=
  sSup (S.1 : Set (TopologicalSpace.Opens X)) = U

theorem sieveCovers_def (U : TopologicalSpace.Opens X)
    (S : Set.Iic (LowerSet.Iic U)) :
    sieveCovers U S = (sSup (S.1 : Set (TopologicalSpace.Opens X)) = U) := rfl

@[simp, grind =]
theorem sieveCovers_iff {U : TopologicalSpace.Opens X}
    {S : Set.Iic (LowerSet.Iic U)} :
    sieveCovers U S ↔ sSup (S.1 : Set (TopologicalSpace.Opens X)) = U := Iff.rfl

/-- Restricted covering predicate (`r-covers`): `S : LowerSet (TopologicalSpace.Opens X)` r-covers
`V` iff `S ⊓ LowerSet.Iic V` covers `V`. -/
def sieveRCovers (V : TopologicalSpace.Opens X)
    (S : LowerSet (TopologicalSpace.Opens X)) : Prop :=
  sSup ((S ⊓ LowerSet.Iic V : LowerSet (TopologicalSpace.Opens X)) :
    Set (TopologicalSpace.Opens X)) = V

theorem sieveRCovers_def (V : TopologicalSpace.Opens X)
    (S : LowerSet (TopologicalSpace.Opens X)) :
    sieveRCovers V S =
      (sSup ((S ⊓ LowerSet.Iic V : LowerSet (TopologicalSpace.Opens X)) :
        Set (TopologicalSpace.Opens X)) = V) := rfl

@[simp, grind =]
theorem sieveRCovers_iff {V : TopologicalSpace.Opens X}
    {S : LowerSet (TopologicalSpace.Opens X)} :
    sieveRCovers V S ↔
      sSup ((S ⊓ LowerSet.Iic V : LowerSet (TopologicalSpace.Opens X)) :
        Set (TopologicalSpace.Opens X)) = V :=
  Iff.rfl

/-- `sieveRCovers V S` holds iff `⟨S ⊓ LowerSet.Iic V, inf_le_right⟩` covers `V`. -/
theorem sieveRCovers_iff_sieveCovers {V : TopologicalSpace.Opens X}
    {S : LowerSet (TopologicalSpace.Opens X)} :
    sieveRCovers V S ↔
      sieveCovers V ⟨S ⊓ LowerSet.Iic V, Set.mem_Iic.mpr inf_le_right⟩ := Iff.rfl

/-- Maximal-sieve axiom $\mathsf{hasmax}_{J_{\mathrm{can}}}$: `LowerSet.Iic U` covers `U`. -/
theorem sieveCovers_hasmax (U : TopologicalSpace.Opens X) :
    sieveCovers U ⟨LowerSet.Iic U, Set.mem_Iic.mpr le_rfl⟩ :=
  le_antisymm (sSup_le fun _ hW ↦ hW) (le_sSup (LowerSet.mem_Iic_iff.mpr le_rfl))

/-- Stability axiom $\mathsf{stab}_{J_{\mathrm{can}}}$: if `V ≤ U` and `S` covers `U`, then
`S.1` r-covers `V`. -/
theorem sieveCovers_stab {U V : TopologicalSpace.Opens X} (hVU : V ≤ U)
    {S : Set.Iic (LowerSet.Iic U)} (hS : sieveCovers U S) : sieveRCovers V S.1 := by
  rw [sieveRCovers_iff]
  refine le_antisymm (sSup_le fun _ hW ↦ hW.2) fun x hxV ↦ ?_
  obtain ⟨W, hWS, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp (hS.symm ▸ hVU hxV)
  exact TopologicalSpace.Opens.mem_sSup.mpr
    ⟨W ⊓ V, ⟨S.1.lower inf_le_left hWS, LowerSet.mem_Iic_iff.mpr inf_le_right⟩, hxW, hxV⟩

/-- Transitivity axiom $\mathsf{trans}_{J_{\mathrm{can}}}$: if `𝒰` covers `U` and `S.1` r-covers
every `V ∈ 𝒰.1`, then `S` covers `U`. -/
theorem sieveCovers_trans {U : TopologicalSpace.Opens X}
    {𝒰 S : Set.Iic (LowerSet.Iic U)} (h𝒰 : sieveCovers U 𝒰)
    (hS : ∀ V ∈ 𝒰.1, sieveRCovers V S.1) : sieveCovers U S := by
  rw [sieveCovers_iff]
  refine le_antisymm (sSup_le fun _ hW ↦ S.2 hW) fun x hxU ↦ ?_
  obtain ⟨V, hV𝒰, hxV⟩ := TopologicalSpace.Opens.mem_sSup.mp (h𝒰.symm ▸ hxU)
  obtain ⟨W, ⟨hWS, _⟩, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp ((hS V hV𝒰).symm ▸ hxV)
  exact TopologicalSpace.Opens.mem_sSup.mpr ⟨W, hWS, hxW⟩

/-- Equivalence between `_root_.Opens.grothendieckTopology X` and `sieveCovers`. -/
theorem mem_grothendieckTopology_iff_sieveCovers {U : TopologicalSpace.Opens X}
    {S : CategoryTheory.Sieve U} :
    S ∈ _root_.Opens.grothendieckTopology X U ↔
      sieveCovers U (PosetSieve.orderIsoIicLowerSet U S) := by
  rw [_root_.Opens.mem_grothendieckTopology, sieveCovers_iff,
    PosetSieve.orderIsoIicLowerSet_apply]
  refine ⟨fun h ↦ le_antisymm (sSup_le fun _ hV ↦ PosetSieve.toLowerSet_le_Iic S hV)
      fun x hxU ↦ ?_,
    fun h x hxU ↦ ?_⟩
  · obtain ⟨V, f, hf, hxV⟩ := h x hxU
    exact TopologicalSpace.Opens.mem_sSup.mpr ⟨V, ⟨CategoryTheory.leOfHom f,
      by rwa [Subsingleton.elim (CategoryTheory.homOfLE (CategoryTheory.leOfHom f)) f]⟩, hxV⟩
  · obtain ⟨V, ⟨hVU, hSV⟩, hxV⟩ := TopologicalSpace.Opens.mem_sSup.mp (h.symm ▸ hxU)
    exact ⟨V, CategoryTheory.homOfLE hVU, hSV, hxV⟩

/-- Inverse equivalence: `L : Set.Iic (LowerSet.Iic U)` covers `U` iff
`PosetSieve.ofLowerSet U L.1` belongs to `_root_.Opens.grothendieckTopology X U`. -/
theorem sieveCovers_iff_ofLowerSet_mem_grothendieckTopology
    {U : TopologicalSpace.Opens X} {L : Set.Iic (LowerSet.Iic U)} :
    sieveCovers U L ↔
      PosetSieve.ofLowerSet U L.1 ∈ _root_.Opens.grothendieckTopology X U := by
  rw [mem_grothendieckTopology_iff_sieveCovers]
  change sieveCovers U L ↔ sieveCovers U
    (PosetSieve.orderIsoIicLowerSet U ((PosetSieve.orderIsoIicLowerSet U).symm L))
  rw [OrderIso.apply_symm_apply]

end CanonicalTopology

end OpensCanonical

/-! ### 2. Grothendieck Subfunctors $J \subseteq \Omega$, Filter Theorem, and Principal Filters -/

/-- A Grothendieck topology on a poset `D` presented as a subfunctor $J \subseteq \Omega$
(`Subfunctor (posetClassifier D)`) satisfying $1_\top \subseteq J \subseteq \Omega$,
$\mathsf{hasmax}_J$, $\mathsf{stab}_J$, and $\mathsf{trans}_J$ (§4.7). -/
@[ext]
structure PosetGrothendieckSubfunctor (D : Type u) [Preorder D] where
  /-- Underlying subfunctor $J \subseteq \Omega$ in $\mathbf{Set}^{\mathbf{D}}$. -/
  subfunctor : Subfunctor (posetClassifier D)
  /-- Truth inclusion $1_\top \subseteq J$. -/
  truth_le : posetTruthSubfunctor D ≤ subfunctor
  /-- Maximal-sieve property ($\mathsf{hasmax}_J$): ${\downarrow}u \in J(u)$ for all `u : D`. -/
  hasmax : ∀ u : D,
    (⟨LowerSet.Iic u, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic (LowerSet.Iic u)) ∈
      subfunctor.obj (OrderDual.toDual u) := fun u ↦ truth_le (OrderDual.toDual u) rfl
  /-- Stability property ($\mathsf{stab}_J$): if `v ≤ u` and `S ∈ J(u)`, then `S ⊓ ↓v ∈ J(v)`. -/
  stab : ∀ {u v : D} (_ : v ≤ u) {S : Set.Iic (LowerSet.Iic u)},
    S ∈ subfunctor.obj (OrderDual.toDual u) →
      (⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic (LowerSet.Iic v)) ∈
        subfunctor.obj (OrderDual.toDual v) :=
    fun {u v} hvu _ hS ↦ subfunctor.map (homOfLE hvu : OrderDual.toDual u ⟶ OrderDual.toDual v) hS
  /-- Transitivity property ($\mathsf{trans}_J$): if `𝒰 ∈ J(u)` and `S ∈ Ω(u)` r-`J`-covers every
  `v ∈ 𝒰`, then `S ∈ J(u)`. -/
  trans : ∀ {u : D} {𝒰 S : Set.Iic (LowerSet.Iic u)},
    𝒰 ∈ subfunctor.obj (OrderDual.toDual u) →
    (∀ v ∈ 𝒰.1,
      (⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic (LowerSet.Iic v)) ∈
        subfunctor.obj (OrderDual.toDual v)) →
    S ∈ subfunctor.obj (OrderDual.toDual u)

namespace PosetGrothendieckSubfunctor

section Preorder

variable {D : Type u} [Preorder D]

/-- Inclusion partial order on `PosetGrothendieckSubfunctor D`. -/
instance instPartialOrder : PartialOrder (PosetGrothendieckSubfunctor D) :=
  PartialOrder.lift PosetGrothendieckSubfunctor.subfunctor fun _ _ ↦ PosetGrothendieckSubfunctor.ext

theorem le_def {J₁ J₂ : PosetGrothendieckSubfunctor D} :
    J₁ ≤ J₂ ↔ J₁.subfunctor ≤ J₂.subfunctor := Iff.rfl

/-- Constructor building a `PosetGrothendieckSubfunctor D` from `covers u S` satisfying `hasmax`,
`stab`, and `trans`. -/
def ofCovers (covers : ∀ u : D, Set.Iic (LowerSet.Iic u) → Prop)
    (hmax : ∀ u : D, covers u ⟨LowerSet.Iic u, Set.mem_Iic.mpr le_rfl⟩)
    (hstab : ∀ {u v : D} (_ : v ≤ u) {S : Set.Iic (LowerSet.Iic u)},
      covers u S → covers v ⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩)
    (htrans : ∀ {u : D} {𝒰 S : Set.Iic (LowerSet.Iic u)},
      covers u 𝒰 →
      (∀ v ∈ 𝒰.1, covers v ⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩) → covers u S) :
    PosetGrothendieckSubfunctor D where
  subfunctor := { obj := fun U ↦ { S | covers (OrderDual.ofDual U) S }
                  map := fun f _ hS ↦ hstab (leOfHom f) hS }
  truth_le U S hS := by
    have heq : S = ⟨LowerSet.Iic (OrderDual.ofDual U), Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext hS
    rw [heq]; exact hmax (OrderDual.ofDual U)
  trans := htrans

@[simp, grind =]
theorem mem_ofCovers_iff (covers : ∀ u : D, Set.Iic (LowerSet.Iic u) → Prop)
    (hmax : ∀ u : D, covers u ⟨LowerSet.Iic u, Set.mem_Iic.mpr le_rfl⟩)
    (hstab : ∀ {u v : D} (_ : v ≤ u) {S : Set.Iic (LowerSet.Iic u)},
      covers u S → covers v ⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩)
    (htrans : ∀ {u : D} {𝒰 S : Set.Iic (LowerSet.Iic u)},
      covers u 𝒰 →
      (∀ v ∈ 𝒰.1, covers v ⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩) → covers u S)
    {u : D} {S : Set.Iic (LowerSet.Iic u)} :
    S ∈ (ofCovers covers hmax hstab htrans).subfunctor.obj (OrderDual.toDual u) ↔ covers u S :=
  Iff.rfl

/-- `J`-covering relation (`S J-covers u`): `S ∈ J(u)`. -/
def covers (J : PosetGrothendieckSubfunctor D) (u : D) (S : Set.Iic (LowerSet.Iic u)) : Prop :=
  S ∈ J.subfunctor.obj (OrderDual.toDual u)

/-- Restricted `J`-covering relation (`S r-J-covers v`): `S ⊓ ↓v ∈ J(v)`. -/
def rCovers (J : PosetGrothendieckSubfunctor D) (v : D) (S : LowerSet D) : Prop :=
  (⟨S ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic (LowerSet.Iic v)) ∈
    J.subfunctor.obj (OrderDual.toDual v)

@[simp, grind =]
theorem covers_iff {J : PosetGrothendieckSubfunctor D} {u : D} {S : Set.Iic (LowerSet.Iic u)} :
    J.covers u S ↔ S ∈ J.subfunctor.obj (OrderDual.toDual u) := Iff.rfl

@[simp, grind =]
theorem rCovers_iff {J : PosetGrothendieckSubfunctor D} {v : D} {S : LowerSet D} :
    J.rCovers v S ↔
      (⟨S ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic (LowerSet.Iic v)) ∈
        J.subfunctor.obj (OrderDual.toDual v) := Iff.rfl

/-- Mathlib `GrothendieckTopology D` associated to `J : PosetGrothendieckSubfunctor D`. -/
def toGrothendieckTopology (J : PosetGrothendieckSubfunctor D) : GrothendieckTopology D where
  sieves u :=
    { S : Sieve u | PosetSieve.orderIsoIicLowerSet u S ∈ J.subfunctor.obj (OrderDual.toDual u) }
  top_mem' u := by
    have htop : PosetSieve.orderIsoIicLowerSet u ⊤ = ⟨LowerSet.Iic u, Set.mem_Iic.mpr le_rfl⟩ :=
      Subtype.ext (PosetSieve.toLowerSet_top u)
    change PosetSieve.orderIsoIicLowerSet u ⊤ ∈ J.subfunctor.obj (OrderDual.toDual u)
    rw [htop]; exact J.hasmax u
  pullback_stable' {u v} {S} f hS := by
    rw [Subsingleton.elim f (homOfLE (leOfHom f))]
    change PosetSieve.orderIsoIicLowerSet v (S.pullback (homOfLE (leOfHom f))) ∈
      J.subfunctor.obj (OrderDual.toDual v)
    rw [← posetClassifier_map_orderIsoIicLowerSet D (leOfHom f) S]
    exact J.stab (leOfHom f) hS
  transitive' {u} {S} hS R hR :=
    J.trans hS fun v hv ↦ by
      obtain ⟨hvu, hSv⟩ := PosetSieve.mem_toLowerSet_iff.mp hv
      have hpull : PosetSieve.orderIsoIicLowerSet v (R.pullback (homOfLE hvu)) ∈
          J.subfunctor.obj (OrderDual.toDual v) := hR hSv
      rwa [← posetClassifier_map_orderIsoIicLowerSet D hvu R] at hpull

@[simp, grind =]
theorem mem_toGrothendieckTopology_iff {J : PosetGrothendieckSubfunctor D} {u : D} {S : Sieve u} :
    S ∈ J.toGrothendieckTopology u ↔
      PosetSieve.orderIsoIicLowerSet u S ∈ J.subfunctor.obj (OrderDual.toDual u) := Iff.rfl

/-- `PosetGrothendieckSubfunctor D` induced by `J : GrothendieckTopology D`. -/
def ofGrothendieckTopology (J : GrothendieckTopology D) : PosetGrothendieckSubfunctor D :=
  ofCovers (fun u S ↦ PosetSieve.ofLowerSet u S.1 ∈ J u) (fun u ↦ by
      have htop : PosetSieve.ofLowerSet u (LowerSet.Iic u) = (⊤ : Sieve u) :=
        Sieve.ext fun _ f ↦ ⟨fun _ ↦ trivial, fun _ ↦ leOfHom f⟩
      change PosetSieve.ofLowerSet u (LowerSet.Iic u) ∈ J u
      rw [htop]; exact J.top_mem u)
    (fun {u v} hvu {S} hS ↦ by
      change PosetSieve.ofLowerSet v (S.1 ⊓ LowerSet.Iic v) ∈ J v
      rw [PosetSieve.ofLowerSet_inf_Iic, ← PosetSieve.pullback_ofLowerSet hvu]
      exact J.pullback_stable (homOfLE hvu) hS)
    (fun {u} {𝒰 S} h𝒰 hS ↦ J.transitive h𝒰 _ fun v f hv ↦ by
      rw [Subsingleton.elim f (homOfLE (leOfHom f)), PosetSieve.pullback_ofLowerSet,
        ← PosetSieve.ofLowerSet_inf_Iic]
      exact hS v hv)

@[simp, grind =]
theorem mem_ofGrothendieckTopology_iff {J : GrothendieckTopology D} {u : D}
    {S : Set.Iic (LowerSet.Iic u)} :
    S ∈ (ofGrothendieckTopology J).subfunctor.obj (OrderDual.toDual u) ↔
      PosetSieve.ofLowerSet u S.1 ∈ J u := Iff.rfl

variable (D) in
/-- Canonical order isomorphism `PosetGrothendieckSubfunctor D ≃o GrothendieckTopology D`. -/
def orderIsoGrothendieckTopology :
    PosetGrothendieckSubfunctor D ≃o GrothendieckTopology D where
  toFun := toGrothendieckTopology
  invFun := ofGrothendieckTopology
  left_inv J := by
    ext U S
    have hEq : PosetSieve.orderIsoIicLowerSet (OrderDual.ofDual U)
        (PosetSieve.ofLowerSet (OrderDual.ofDual U) S.1) = S :=
      Subtype.ext (PosetSieve.toLowerSet_ofLowerSet_of_le S.2)
    exact (mem_ofGrothendieckTopology_iff (u := OrderDual.ofDual U) (S := S)).trans
      ((mem_toGrothendieckTopology_iff (J := J)).trans (by rw [hEq]; rfl))
  right_inv J := by
    ext u S
    change PosetSieve.ofLowerSet u (PosetSieve.orderIsoIicLowerSet u S).1 ∈ J u ↔ S ∈ J u
    change (PosetSieve.orderIsoIicLowerSet u).symm (PosetSieve.orderIsoIicLowerSet u S) ∈ J u ↔ _
    rw [OrderIso.symm_apply_apply]
  map_rel_iff' {J₁ J₂} :=
    ⟨fun h U S hS ↦ by
        have hEq : PosetSieve.orderIsoIicLowerSet (OrderDual.ofDual U)
            (PosetSieve.ofLowerSet (OrderDual.ofDual U) S.1) = S :=
          Subtype.ext (PosetSieve.toLowerSet_ofLowerSet_of_le S.2)
        have hmem : PosetSieve.ofLowerSet (OrderDual.ofDual U) S.1 ∈
            J₂.toGrothendieckTopology (OrderDual.ofDual U) :=
          h (OrderDual.ofDual U) (mem_toGrothendieckTopology_iff.mpr (hEq.symm ▸ hS))
        rw [mem_toGrothendieckTopology_iff, hEq] at hmem; exact hmem,
      fun h u S hS ↦ h (OrderDual.toDual u) hS⟩

variable (D) in
theorem orderIsoGrothendieckTopology_def :
    (orderIsoGrothendieckTopology D : PosetGrothendieckSubfunctor D → GrothendieckTopology D) =
      toGrothendieckTopology := rfl

@[simp, grind =]
theorem orderIsoGrothendieckTopology_apply (J : PosetGrothendieckSubfunctor D) :
    orderIsoGrothendieckTopology D J = J.toGrothendieckTopology := rfl

@[simp, grind =]
theorem orderIsoGrothendieckTopology_symm_apply (J : GrothendieckTopology D) :
    (orderIsoGrothendieckTopology D).symm J = ofGrothendieckTopology J := rfl

/-! #### Filter Structure on Every Fiber $J(u)$ (Theorem 4.8.1) -/

/-- Filter property (1): `⊤ = ⟨LowerSet.Iic u, le_rfl⟩ ∈ J(u)` for every `u : D`. -/
@[simp]
theorem top_mem_obj (J : PosetGrothendieckSubfunctor D) (u : D) :
    (⊤ : Set.Iic (LowerSet.Iic u)) ∈ J.subfunctor.obj (OrderDual.toDual u) := J.hasmax u

/-- **Theorem 4.8.1(2) (`\ded{J(u)-is-a-filter-2}`)**: every fiber `J(u)` is upward closed in
`Ω(u) = Set.Iic (LowerSet.Iic u)`. -/
theorem mem_obj_of_le (J : PosetGrothendieckSubfunctor D) {u : D}
    {R S : Set.Iic (LowerSet.Iic u)} (hRS : R ≤ S)
    (hR : R ∈ J.subfunctor.obj (OrderDual.toDual u)) :
    S ∈ J.subfunctor.obj (OrderDual.toDual u) :=
  J.trans hR fun v hvR ↦ by
    have hinf : (⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic (LowerSet.Iic v)) =
        ⟨LowerSet.Iic v, Set.mem_Iic.mpr le_rfl⟩ :=
      Subtype.ext (inf_eq_right.mpr (LowerSet.Iic_le.mpr (hRS hvR)))
    rw [hinf]; exact J.hasmax v

/-- **Theorem 4.8.1(3) (`\ded{2.4b}`)**: every fiber `J(u)` is closed under binary meets `R ⊓ S`
in `Ω(u) = Set.Iic (LowerSet.Iic u)`. -/
theorem inf_mem_obj (J : PosetGrothendieckSubfunctor D) {u : D}
    {R S : Set.Iic (LowerSet.Iic u)}
    (hR : R ∈ J.subfunctor.obj (OrderDual.toDual u))
    (hS : S ∈ J.subfunctor.obj (OrderDual.toDual u)) :
    R ⊓ S ∈ J.subfunctor.obj (OrderDual.toDual u) :=
  J.trans hR fun v hvR ↦ by
    have heq :
        (⟨(R ⊓ S).1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic (LowerSet.Iic v)) =
          ⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ := by
      apply Subtype.ext; change (R.1 ⊓ S.1) ⊓ LowerSet.Iic v = S.1 ⊓ LowerSet.Iic v
      rw [inf_right_comm, inf_eq_right.mpr (LowerSet.Iic_le.mpr hvR), inf_comm]
    rw [heq]; exact J.stab (R.2 hvR) hS

/-- **Theorem 4.8.1 (`thm:every-Ju-is-a-filter`)**: every fiber `J(u)` of
`J : PosetGrothendieckSubfunctor D` is an order filter (`Order.IsPFilter`) on
`Ω(u) = Set.Iic (LowerSet.Iic u)`. -/
theorem isPFilter_obj (J : PosetGrothendieckSubfunctor D) (u : D) :
    Order.IsPFilter (J.subfunctor.obj (OrderDual.toDual u)) :=
  Order.IsPFilter.of_def ⟨⊤, J.top_mem_obj u⟩
    (fun _ hR _ hS ↦ ⟨_, J.inf_mem_obj hR hS, inf_le_left, inf_le_right⟩)
    fun hRS hR ↦ J.mem_obj_of_le hRS hR

/-- Bundled order filter `juPFilter J u : Order.PFilter (Set.Iic (LowerSet.Iic u))`. -/
def juPFilter (J : PosetGrothendieckSubfunctor D) (u : D) :
    Order.PFilter (Set.Iic (LowerSet.Iic u)) := (J.isPFilter_obj u).toPFilter

theorem juPFilter_def (J : PosetGrothendieckSubfunctor D) (u : D) :
    J.juPFilter u = (J.isPFilter_obj u).toPFilter := rfl

@[simp, grind =]
theorem mem_juPFilter_iff {J : PosetGrothendieckSubfunctor D} {u : D}
    {S : Set.Iic (LowerSet.Iic u)} :
    S ∈ J.juPFilter u ↔ S ∈ J.subfunctor.obj (OrderDual.toDual u) := Iff.rfl

/-- For every `J : GrothendieckTopology D` and `u : D`, `J u` is an order filter on `Sieve u`. -/
theorem isPFilter_sieves (J : GrothendieckTopology D) (u : D) : Order.IsPFilter (J u) :=
  Order.IsPFilter.of_def ⟨⊤, J.top_mem u⟩
    (fun _ hR _ hS ↦ ⟨_, J.intersection_covering hR hS, inf_le_left, inf_le_right⟩)
    fun hRS hR ↦ J.superset_covering hRS hR

/-- Bundled order filter of `J`-covering sieves on `u : D`. -/
def sievesPFilter (J : GrothendieckTopology D) (u : D) : Order.PFilter (Sieve u) :=
  (isPFilter_sieves J u).toPFilter

@[simp, grind =]
theorem mem_sievesPFilter_iff {J : GrothendieckTopology D} {u : D} {S : Sieve u} :
    S ∈ sievesPFilter J u ↔ S ∈ J u := Iff.rfl

end Preorder

section FinitePrincipal

/-- Every order filter `F : Order.PFilter P` on a finite complete lattice contains
`sInf (F : Set P)`. -/
theorem pfilter_sInf_mem_of_finite {P : Type*} [CompleteLattice P] [Finite P]
    (F : Order.PFilter P) : sInf (F : Set P) ∈ F := by
  classical
  let s : Finset P := (Set.toFinite (F : Set P)).toFinset
  have hmem_inf : ∀ t : Finset P, (∀ x ∈ t, x ∈ F) → t.inf id ∈ F := fun t ↦
    Finset.induction_on t (fun _ ↦ F.top_mem) fun a t _ ih ht ↦ by
      rw [Finset.inf_insert]
      exact F.inf_mem (ht a (Finset.mem_insert_self a t))
        (ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx))
  have hsInf : s.inf id = sInf (F : Set P) :=
    le_antisymm (le_sInf fun _ hx ↦ Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hx))
      (Finset.le_inf fun _ hx ↦ sInf_le ((Set.Finite.mem_toFinset _).mp hx))
  rw [← hsInf]; exact hmem_inf s fun _ hx ↦ (Set.Finite.mem_toFinset _).mp hx

/-- Every order filter `F : Order.PFilter P` on a finite complete lattice is principal, generated
by `sInf (F : Set P)`. -/
theorem pfilter_eq_principal_sInf_of_finite {P : Type*} [CompleteLattice P] [Finite P]
    (F : Order.PFilter P) : F = Order.PFilter.principal (sInf (F : Set P)) :=
  SetLike.ext fun x ↦ by
    rw [Order.PFilter.mem_principal]
    exact ⟨fun hx ↦ sInf_le hx, fun hle ↦ F.mem_of_le hle (pfilter_sInf_mem_of_finite F)⟩

variable {D : Type u} [Preorder D] [Finite D]

/-- When `D` is finite, every filter `F` on `Ω(u) = Set.Iic (LowerSet.Iic u)` contains its infimum
`sInf (F : Set _)`. -/
theorem pfilter_sInf_mem_iic_lowerSet {u : D} (F : Order.PFilter (Set.Iic (LowerSet.Iic u))) :
    sInf (F : Set (Set.Iic (LowerSet.Iic u))) ∈ F := by
  have : Finite (LowerSet D) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact pfilter_sInf_mem_of_finite F

/-- When `D` is finite, every filter `F` on `Ω(u) = Set.Iic (LowerSet.Iic u)` equals
`Order.PFilter.principal (sInf (F : Set _))`. -/
theorem pfilter_eq_principal_sInf_iic_lowerSet {u : D}
    (F : Order.PFilter (Set.Iic (LowerSet.Iic u))) :
    F = Order.PFilter.principal (sInf (F : Set (Set.Iic (LowerSet.Iic u)))) := by
  have : Finite (LowerSet D) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact pfilter_eq_principal_sInf_of_finite F

/-- On a finite preorder `D`, every Grothendieck topology filter `J.juPFilter u` contains
`sInf (J.juPFilter u : Set _)`. -/
theorem sInf_juPFilter_mem (J : PosetGrothendieckSubfunctor D) (u : D) :
    sInf (J.juPFilter u : Set (Set.Iic (LowerSet.Iic u))) ∈ J.juPFilter u :=
  pfilter_sInf_mem_iic_lowerSet (J.juPFilter u)

/-- On a finite preorder `D`, every Grothendieck topology filter `J.juPFilter u` is principal,
generated by $\bigwedge J(u) = \mathrm{sInf}(J.\mathrm{juPFilter}\; u)$. -/
theorem juPFilter_eq_principal_sInf (J : PosetGrothendieckSubfunctor D) (u : D) :
    J.juPFilter u =
      Order.PFilter.principal (sInf (J.juPFilter u : Set (Set.Iic (LowerSet.Iic u)))) :=
  pfilter_eq_principal_sInf_iic_lowerSet (J.juPFilter u)

/-- Compact representation of `J(u)` on a finite preorder `D`: `S ∈ J(u)` iff
`sInf (J.juPFilter u : Set _) ≤ S`. -/
theorem mem_obj_iff_sInf_juPFilter_le (J : PosetGrothendieckSubfunctor D) (u : D)
    (S : Set.Iic (LowerSet.Iic u)) :
    S ∈ J.subfunctor.obj (OrderDual.toDual u) ↔
      sInf (J.juPFilter u : Set (Set.Iic (LowerSet.Iic u))) ≤ S := by
  rw [← mem_juPFilter_iff]; conv_lhs => rw [J.juPFilter_eq_principal_sInf u]
  exact Order.PFilter.mem_principal

end FinitePrincipal

end PosetGrothendieckSubfunctor

namespace OpensCanonical

/-- Canonical Grothendieck topology $J_{\mathrm{can}}$ on `TopologicalSpace.Opens X` bundled as a
`PosetGrothendieckSubfunctor (TopologicalSpace.Opens X)`. -/
def opensGrothendieckSubfunctor (X : Type u) [TopologicalSpace X] :
    PosetGrothendieckSubfunctor (TopologicalSpace.Opens X) :=
  PosetGrothendieckSubfunctor.ofCovers
    (fun U S ↦ sieveCovers U S) sieveCovers_hasmax sieveCovers_stab sieveCovers_trans

@[simp, grind =]
theorem mem_opensGrothendieckSubfunctor_iff {X : Type u} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} {S : Set.Iic (LowerSet.Iic U)} :
    S ∈ (opensGrothendieckSubfunctor X).subfunctor.obj (OrderDual.toDual U) ↔
      sieveCovers U S :=
  Iff.rfl

/-- `opensGrothendieckSubfunctor X` maps to `_root_.Opens.grothendieckTopology X`. -/
@[simp]
theorem toGrothendieckTopology_opensGrothendieckSubfunctor (X : Type u) [TopologicalSpace X] :
    (opensGrothendieckSubfunctor X).toGrothendieckTopology =
      _root_.Opens.grothendieckTopology X := by
  ext U S
  rw [PosetGrothendieckSubfunctor.mem_toGrothendieckTopology_iff,
    mem_opensGrothendieckSubfunctor_iff, mem_grothendieckTopology_iff_sieveCovers]

end OpensCanonical

/-! ### 3. Concrete `LittleN` Benchmarks (§4.1–§4.8) -/

/-- The 4-element 2-column N-poset `LittleN` (`1_`, `_1`, `2_`, `_2`) with non-identity inequalities
`L1 ≤ L2`, `R1 ≤ L2`, and `R1 ≤ R2`. -/
inductive LittleN : Type
  | /-- Bottom-left vertex $1\underline{\;}$. -/ L1
  | /-- Bottom-right vertex $\underline{\;}1$. -/ R1
  | /-- Top-left vertex $2\underline{\;}$. -/ L2
  | /-- Top-right vertex $\underline{\;}2$. -/ R2
  deriving DecidableEq, Repr

namespace LittleN

/-- Decidable boolean order test on `LittleN`. -/
def leBool : LittleN → LittleN → Bool
  | .L1, .L1 | .L1, .L2 | .R1, .R1 | .R1, .L2 | .R1, .R2 | .L2, .L2 | .R2, .R2 => true
  | _, _ => false

/-- Partial order on `LittleN` with `L1 ≤ L2`, `R1 ≤ L2`, and `R1 ≤ R2`. -/
instance instPartialOrder : PartialOrder LittleN where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Computable decidability of `(· ≤ ·)` on `LittleN`. -/
instance instDecidableRelLE : DecidableRel ((· ≤ ·) : LittleN → LittleN → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Explicit `Fintype` instance on `LittleN`. -/
instance instFintype : Fintype LittleN where
  elems := {.L1, .R1, .L2, .R2}
  complete x := by cases x <;> decide

/-- `LittleN` has cardinality `4`. -/
@[simp]
theorem card_littleN : Fintype.card LittleN = 4 := rfl

/-- Construct a `LowerSet LittleN` from a downward-closed `Finset LittleN`. -/
def ofFinset (s : Finset LittleN)
    (hs : ∀ a ∈ s, ∀ b : LittleN, b ≤ a → b ∈ s := by decide) : LowerSet LittleN :=
  ⟨(s : Set LittleN), fun a b hba ha ↦ hs a ha b hba⟩

@[simp]
theorem mem_ofFinset_iff {s : Finset LittleN}
    {hs : ∀ a ∈ s, ∀ b : LittleN, b ≤ a → b ∈ s} {x : LittleN} :
    x ∈ ofFinset s hs ↔ x ∈ s := Iff.rfl

/-- Downset `00 = ∅` of `LittleN`. -/
def l00 : LowerSet LittleN := ofFinset ∅

/-- Downset `01 = {_1}` of `LittleN`. -/
def l01 : LowerSet LittleN := ofFinset {.R1}

/-- Downset `02 = {_1, _2}` of `LittleN`. -/
def l02 : LowerSet LittleN := ofFinset {.R1, .R2}

/-- Downset `10 = {1_}` of `LittleN`. -/
def l10 : LowerSet LittleN := ofFinset {.L1}

/-- Downset `11 = {1_, _1}` of `LittleN`. -/
def l11 : LowerSet LittleN := ofFinset {.L1, .R1}

/-- Downset `12 = {1_, _1, _2}` of `LittleN`. -/
def l12 : LowerSet LittleN := ofFinset {.L1, .R1, .R2}

/-- Downset `21 = {2_, 1_, _1}` (`= ↓2_`) of `LittleN`. -/
def l21 : LowerSet LittleN := ofFinset {.L2, .L1, .R1}

/-- Downset `22 = {2_, _2, 1_, _1}` (`= ⊤`) of `LittleN`. -/
def l22 : LowerSet LittleN := ofFinset {.L2, .R2, .L1, .R1}

/-- Bijection between `LowerSet LittleN` and downward-closed `Finset LittleN` subsets. -/
noncomputable def lowerSetEquivFinset :
    LowerSet LittleN ≃ { s : Finset LittleN // ∀ a ∈ s, ∀ b : LittleN, b ≤ a → b ∈ s } where
  toFun S := by
    classical
    exact ⟨Finset.univ.filter (· ∈ S), fun a ha b hba ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, S.lower hba (Finset.mem_filter.mp ha).2⟩⟩
  invFun s := ofFinset s.1 s.2
  left_inv S := by classical ext x; simp
  right_inv s := by classical apply Subtype.ext; ext x; simp

/-- `Fintype` instance on `LowerSet LittleN`. -/
noncomputable instance instFintypeLowerSet : Fintype (LowerSet LittleN) :=
  Fintype.ofEquiv _ lowerSetEquivFinset.symm

/-- `LowerSet LittleN` ($H = \mathsf{Subsets}(1_{\mathbf{E}})$) has cardinality `8`. -/
theorem card_lowerSet : Fintype.card (LowerSet LittleN) = 8 :=
  (Fintype.card_congr lowerSetEquivFinset).trans (by decide)

/-- Principal downsets of `LittleN`: `↓2_ = 21`, `↓_2 = 02`, `↓1_ = 10`, `↓_1 = 01`. -/
theorem Iic_eq_piles :
    LowerSet.Iic (.L2 : LittleN) = l21 ∧ LowerSet.Iic (.R2 : LittleN) = l02 ∧
      LowerSet.Iic (.L1 : LittleN) = l10 ∧ LowerSet.Iic (.R1 : LittleN) = l01 := by
  refine ⟨SetLike.ext fun x ↦ ?_, SetLike.ext fun x ↦ ?_,
    SetLike.ext fun x ↦ ?_, SetLike.ext fun x ↦ ?_⟩ <;>
    (simp only [l21, l02, l10, l01, mem_ofFinset_iff, LowerSet.mem_Iic_iff]; revert x; decide)

/-- Bijection between `Set.Iic (LowerSet.Iic u)` and downward-closed `Finset LittleN` subsets
bounded by `u`. -/
noncomputable def iicLowerSetEquivFinset (u : LittleN) :
    Set.Iic (LowerSet.Iic u) ≃
      { s : Finset LittleN // (∀ x ∈ s, x ≤ u) ∧ ∀ a ∈ s, ∀ b : LittleN, b ≤ a → b ∈ s } where
  toFun S := by
    classical
    exact ⟨Finset.univ.filter (· ∈ S.1), ⟨fun x hx ↦ S.2 (Finset.mem_filter.mp hx).2,
      fun a ha b hba ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, S.1.lower hba (Finset.mem_filter.mp ha).2⟩⟩⟩
  invFun s := ⟨ofFinset s.1 s.2.2, Set.mem_Iic.mpr fun x hx ↦ s.2.1 x hx⟩
  left_inv S := by classical apply Subtype.ext; ext x; simp
  right_inv s := by classical apply Subtype.ext; ext x; simp

/-- `Fintype` instance on `Set.Iic (LowerSet.Iic u)` for every `u : LittleN`. -/
noncomputable instance instFintypeIicLowerSet (u : LittleN) :
    Fintype (Set.Iic (LowerSet.Iic u)) := Fintype.ofEquiv _ (iicLowerSetEquivFinset u).symm

/-- The classifier fiber `Ω(2_) = Set.Iic (LowerSet.Iic L2)` has cardinality `5`. -/
theorem card_iic_L2 : Fintype.card (Set.Iic (LowerSet.Iic (.L2 : LittleN))) = 5 :=
  (Fintype.card_congr (iicLowerSetEquivFinset .L2)).trans (by decide)

/-- Restriction benchmark `11 ∩ ↓1_ = 10` (`Ω(2_ → 1_)(11) = 10`). -/
theorem l11_inf_Iic_L1 : l11 ⊓ LowerSet.Iic (.L1 : LittleN) = l10 :=
  SetLike.ext fun x ↦ by
    simp only [l11, l10, LowerSet.mem_inf_iff, mem_ofFinset_iff, LowerSet.mem_Iic_iff]
    revert x; decide

/-- Functorial restriction benchmark on `posetClassifier LittleN`: `Ω(2_ → 1_)(11) = 10`. -/
theorem posetClassifier_map_L2_L1_l11 :
    ((posetClassifier LittleN).map
      (homOfLE (by decide : (.L1 : LittleN) ≤ .L2) :
        OrderDual.toDual (.L2 : LittleN) ⟶ OrderDual.toDual .L1)
      ⟨l11, Set.mem_Iic.mpr fun x hx ↦ by
        change x ∈ ({.L1, .R1} : Finset LittleN) at hx; change x ≤ .L2
        revert hx x; decide⟩).1 = l10 := l11_inf_Iic_L1

/-! #### Classifying Map Benchmark (`\diag{PB-LittleN}`: $\chi_f(2 \in B(2\underline{\;})) = 11$) -/

/-- Fiber membership of Ochs's benchmark functor $B \in \mathbf{Set}^{\mathrm{LittleN}}$
(`B(2_) = {1, 2}`, `B(_2) = {3, 4}`, `B(1_) = {5}`, `B(_1) = {6}`). -/
def littleNBFiber : LittleN → Finset (Fin 7)
  | .L2 => {1, 2} | .R2 => {3, 4} | .L1 => {5} | .R1 => {6}

/-- Raw transition action on `Fin 7` underlying `littleNB`. -/
def littleNBRawMap (u v : LittleN) (x : Fin 7) : Fin 7 :=
  if u = v then x else if v = .L1 then 5 else 6

/-- `littleNBRawMap u v` maps `littleNBFiber u` into `littleNBFiber v` when `v ≤ u`. -/
theorem littleNBRawMap_mem {u v : LittleN} (h : v ≤ u) {x : Fin 7}
    (hx : x ∈ littleNBFiber u) : littleNBRawMap u v x ∈ littleNBFiber v := by
  revert h hx x; cases u <;> cases v <;> decide

/-- Benchmark functor $B : \mathrm{LittleN}^{\mathrm{od}} \to \mathrm{Type}$ from
`\diag{PB-LittleN}`. -/
@[implicit_reducible]
def littleNB : LittleNᵒᵈ ⥤ Type where
  obj U := { x : Fin 7 // x ∈ littleNBFiber (OrderDual.ofDual U) }
  map {U V} _ := ↾fun (x : { x : Fin 7 // x ∈ littleNBFiber (OrderDual.ofDual U) }) ↦
    ⟨littleNBRawMap (OrderDual.ofDual U) (OrderDual.ofDual V) x.1,
      littleNBRawMap_mem (leOfHom ‹_›) x.2⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun ⟨x, _⟩ ↦ Subtype.ext <| by
    change littleNBRawMap (OrderDual.ofDual U) (OrderDual.ofDual U) x = x; simp [littleNBRawMap]
  map_comp {U V W} f g := ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    have hf : OrderDual.ofDual V ≤ OrderDual.ofDual U := leOfHom f
    have hg : OrderDual.ofDual W ≤ OrderDual.ofDual V := leOfHom g
    change littleNBRawMap (OrderDual.ofDual U) (OrderDual.ofDual W) x =
      littleNBRawMap (OrderDual.ofDual V) (OrderDual.ofDual W)
        (littleNBRawMap (OrderDual.ofDual U) (OrderDual.ofDual V) x)
    revert hf hg hx x
    cases OrderDual.ofDual U <;> cases OrderDual.ofDual V <;> cases OrderDual.ofDual W <;> decide

/-- Benchmark subfunctor $A \subseteq B$ from `\diag{PB-LittleN}` (`A(2_) = ∅`, `A(_2) = {4}`,
`A(1_) = {5}`, `A(_1) = {6}`). -/
def littleNA : Subfunctor littleNB where
  obj U := { x : { x : Fin 7 // x ∈ littleNBFiber (OrderDual.ofDual U) } |
    x.1 ∈ ({4, 5, 6} : Finset (Fin 7)) }
  map {U V} f := by
    rintro ⟨x, hx⟩ hA
    have hf : OrderDual.ofDual V ≤ OrderDual.ofDual U := leOfHom f
    change littleNBRawMap (OrderDual.ofDual U) (OrderDual.ofDual V) x ∈ ({4, 5, 6} : Finset (Fin 7))
    change x ∈ ({4, 5, 6} : Finset (Fin 7)) at hA
    revert hf hx hA x; cases OrderDual.ofDual U <;> cases OrderDual.ofDual V <;> decide

/-- Element `2 ∈ B(2_)` in `littleNB`. -/
def littleNB2 : littleNB.obj (OrderDual.toDual .L2) := ⟨2, by decide⟩

/-- Verification of Ochs's classifying map calculation (`\diag{PB-LittleN}`):
$\chi_A(2 \in B(2\underline{\;})) = 11$. -/
theorem posetChi_littleNA_L2_b2 : (posetChi littleNA .L2 littleNB2).1 = l11 :=
  SetLike.ext fun v ↦ by
    rw [mem_posetChi_iff, l11, mem_ofFinset_iff]
    change (∃ _ : v ≤ .L2, littleNBRawMap .L2 v 2 ∈ ({4, 5, 6} : Finset (Fin 7))) ↔
      v ∈ ({.L1, .R1} : Finset LittleN)
    revert v; decide

/-- Positive and negative pullback recovery checks on `littleNA`: `4 ∈ A(_2)` has
`χ_A(4) = 02 = ↓_2`, whereas `3 ∉ A(_2)` has `χ_A(3) = 01 ≠ 02`. -/
theorem posetChi_littleNA_R2_b4_and_b3 :
    (posetChi littleNA .R2 ⟨4, by decide⟩).1 = l02 ∧
      (posetChi littleNA .R2 ⟨3, by decide⟩).1 = l01 := by
  refine ⟨SetLike.ext fun v ↦ ?_, SetLike.ext fun v ↦ ?_⟩
  · rw [mem_posetChi_iff, l02, mem_ofFinset_iff]
    change (∃ _ : v ≤ .R2, littleNBRawMap .R2 v 4 ∈ ({4, 5, 6} : Finset (Fin 7))) ↔
      v ∈ ({.R1, .R2} : Finset LittleN)
    revert v; decide
  · rw [mem_posetChi_iff, l01, mem_ofFinset_iff]
    change (∃ _ : v ≤ .R2, littleNBRawMap .R2 v 3 ∈ ({4, 5, 6} : Finset (Fin 7))) ↔
      v ∈ ({.R1} : Finset LittleN)
    revert v; decide

/-! #### Principal-Filter Grothendieck Topology Benchmark ($\bigwedge J(u)$ on `LittleN`) -/

/-- The Grothendieck topology $J \subseteq \Omega$ on `LittleN` generated by `{L1}` (`{1_}`),
realizing `⋀ J(2_) = 10`, `⋀ J(_2) = 00`, `⋀ J(1_) = 10`, `⋀ J(_1) = 00`. -/
def exampleTopology : PosetGrothendieckSubfunctor LittleN :=
  PosetGrothendieckSubfunctor.ofGrothendieckTopology
    (posetGrothendieckTopologyOfSet {(.L1 : LittleN)})

private lemma mem_exampleTopology_iff {u : LittleN} {S : Set.Iic (LowerSet.Iic u)} :
    S ∈ exampleTopology.subfunctor.obj (OrderDual.toDual u) ↔
      ({(.L1 : LittleN)} : Set LittleN) ∩ Set.Iic u ⊆ (S.1 : Set LittleN) := by
  simp only [exampleTopology, PosetGrothendieckSubfunctor.mem_ofGrothendieckTopology_iff,
    mem_posetGrothendieckTopologyOfSet_iff, PosetSieve.toLowerSet_ofLowerSet_of_le S.2]

private lemma sInf_exampleTopology_of_mem {u : LittleN}
    (hu : (.L1 : LittleN) ≤ u := by decide) :
    (sInf (exampleTopology.juPFilter u : Set (Set.Iic (LowerSet.Iic u)))).1 = l10 := by
  have h10_le : l10 ≤ LowerSet.Iic u := fun x hx ↦ by
    change x ∈ ({.L1} : Finset LittleN) at hx; exact Finset.mem_singleton.mp hx ▸ hu
  have hmem : (⟨l10, Set.mem_Iic.mpr h10_le⟩ : Set.Iic (LowerSet.Iic u)) ∈
      exampleTopology.juPFilter u := by
    rw [PosetGrothendieckSubfunctor.mem_juPFilter_iff, mem_exampleTopology_iff]
    rintro x ⟨rfl, _⟩; exact Finset.mem_singleton_self L1
  refine le_antisymm (Subtype.coe_le_coe.mpr (sInf_le hmem)) ?_
  rw [Set.Iic.coe_sInf]; refine le_inf h10_le (le_sInf ?_)
  rintro _ ⟨S, hS, rfl⟩
  rw [SetLike.mem_coe, PosetGrothendieckSubfunctor.mem_juPFilter_iff, mem_exampleTopology_iff] at hS
  intro x hx; rw [Finset.mem_singleton.mp hx]; exact hS ⟨rfl, Set.mem_Iic.mpr hu⟩

private lemma sInf_exampleTopology_of_not_le {u : LittleN}
    (hu : ¬ (.L1 : LittleN) ≤ u := by decide) :
    (sInf (exampleTopology.juPFilter u : Set (Set.Iic (LowerSet.Iic u)))).1 = l00 := by
  have h00_le : l00 ≤ LowerSet.Iic u := fun _ hx ↦ by simp [ofFinset, l00] at hx
  have hmem : (⟨l00, Set.mem_Iic.mpr h00_le⟩ : Set.Iic (LowerSet.Iic u)) ∈
      exampleTopology.juPFilter u := by
    rw [PosetGrothendieckSubfunctor.mem_juPFilter_iff, mem_exampleTopology_iff]
    rintro x ⟨rfl, hx⟩; exact absurd hx hu
  exact le_antisymm (Subtype.coe_le_coe.mpr (sInf_le hmem)) fun _ hx ↦ by simp [ofFinset, l00] at hx

/-- Principal-filter generator at `2_`: $\bigwedge J(2\underline{\;}) = 10$. -/
theorem sInf_exampleTopology_L2 :
    (sInf (exampleTopology.juPFilter (.L2 : LittleN) :
      Set (Set.Iic (LowerSet.Iic (.L2 : LittleN))))).1 = l10 := sInf_exampleTopology_of_mem

/-- Principal-filter generator at `_2`: $\bigwedge J(\underline{\;}2) = 00$. -/
theorem sInf_exampleTopology_R2 :
    (sInf (exampleTopology.juPFilter (.R2 : LittleN) :
      Set (Set.Iic (LowerSet.Iic (.R2 : LittleN))))).1 = l00 := sInf_exampleTopology_of_not_le

/-- Principal-filter generator at `1_`: $\bigwedge J(1\underline{\;}) = 10$. -/
theorem sInf_exampleTopology_L1 :
    (sInf (exampleTopology.juPFilter (.L1 : LittleN) :
      Set (Set.Iic (LowerSet.Iic (.L1 : LittleN))))).1 = l10 := sInf_exampleTopology_of_mem

/-- Principal-filter generator at `_1`: $\bigwedge J(\underline{\;}1) = 00$. -/
theorem sInf_exampleTopology_R1 :
    (sInf (exampleTopology.juPFilter (.R1 : LittleN) :
      Set (Set.Iic (LowerSet.Iic (.R1 : LittleN))))).1 = l00 := sInf_exampleTopology_of_not_le

/-- Strict chain `1_⊤ < J < Ω` (`\DA ⊂ \DB ⊂ \DC`) for `exampleTopology` on `LittleN`. -/
theorem truth_lt_exampleTopology_lt_top :
    posetTruthSubfunctor LittleN < exampleTopology.subfunctor ∧
      exampleTopology.subfunctor < (⊤ : Subfunctor (posetClassifier LittleN)) := by
  have h10_le : l10 ≤ LowerSet.Iic (.L2 : LittleN) := fun x hx ↦ by
    cases x <;> simp [ofFinset, l10] at hx; exact (by decide : (.L1 : LittleN) ≤ .L2)
  have h00_le : l00 ≤ LowerSet.Iic (.L2 : LittleN) := fun _ hx ↦ by simp [ofFinset, l00] at hx
  refine ⟨lt_of_le_of_ne exampleTopology.truth_le fun h ↦ ?_, lt_top_iff_ne_top.mpr fun h ↦ ?_⟩
  · have hmem : (⟨l10, Set.mem_Iic.mpr h10_le⟩ : Set.Iic (LowerSet.Iic (.L2 : LittleN))) ∈
        exampleTopology.subfunctor.obj (OrderDual.toDual .L2) := by
      rw [mem_exampleTopology_iff]; rintro x ⟨rfl, _⟩; exact Finset.mem_singleton_self L1
    rw [← h, mem_posetTruthSubfunctor_iff] at hmem
    have heq : l10 = l21 := hmem.trans Iic_eq_piles.1
    have hL2 : (.L2 : LittleN) ∈ l10 := by rw [heq]; simp [ofFinset, l21]
    simp [ofFinset, l10] at hL2
  · have hmem : (⟨l00, Set.mem_Iic.mpr h00_le⟩ : Set.Iic (LowerSet.Iic (.L2 : LittleN))) ∈
        exampleTopology.subfunctor.obj (OrderDual.toDual .L2) := by rw [h]; trivial
    have hL1 : (.L1 : LittleN) ∈ l00 := mem_exampleTopology_iff.mp hmem ⟨rfl, by decide⟩
    simp [ofFinset, l00] at hL1

end LittleN

end Papers.arxiv_2107_11301
