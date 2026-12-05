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

public import PaperLib.CategoryTheory.Sites.HeytingSieve.Basic
public import Papers.arxiv_2107_11301.PresheafInclusions

/-!
# Poset Functor Topoi $\mathbf{Set}^{\mathbf{D}}$, Heyting Algebra $H$, and Element Posets

This module formalizes Section 4 (introductory conventions and Subsections 4.1–4.2) of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`), together with the self-contained poset–sieve–downset dictionary:

1. **Poset–sieve–downset dictionary**: `subfunctorTerminalDualOrderIsoLowerSet`,
   `lowerSetIicOrderIsoLowerSetIic`, `PosetSieve.toLowerSet`, `PosetSieve.orderIsoIicLowerSet`,
   `PosetDownset.toSieve`, and `posetGrothendieckTopologyOfSet`.
2. **Poset functor topos $\mathbf{Set}^{\mathbf{D}}$ and Heyting algebra $H$ (Section 4.1)**: models
   covariant functors on $\mathbf{D}$ ($u \to v$ when $v \le u$) via `Dᵒᵈ ⥤ Type w`, defines
   `posetTerminal D`, and identifies `Subfunctor (posetTerminal D)` with `LowerSet D` via
   `subfunctorPosetTerminalOrderIsoLowerSet`, preserving `⊤`, `⊥`, `⊓`, `⊔`, `⇨`, and `ᶜ`.
3. **Element poset $\mathsf{Po}(B)$, inverse $\mathsf{Ob}$, and ${\downarrow}(b \in B(u))$ (§4.2)**:
   defines `PosetElements B` with equivalences to `Functor.Elements B`, establishes
   `subfunctorOrderIsoLowerSetElements B : Subfunctor B ≃o LowerSet (PosetElements B)`, and
   defines the subterminal principal element subfunctor `elemDownSubfunctor B u b`.

## Main declarations

- `Papers.arxiv_2107_11301.subfunctorTerminalDualOrderIsoLowerSet`,
  `Papers.arxiv_2107_11301.PosetSieve.orderIsoIicLowerSet`,
  `Papers.arxiv_2107_11301.posetGrothendieckTopologyOfSet`
- `Papers.arxiv_2107_11301.posetTerminal`,
  `Papers.arxiv_2107_11301.posetTerminalIsTerminal`,
  `Papers.arxiv_2107_11301.toPosetTerminal`,
  `Papers.arxiv_2107_11301.subfunctorPosetTerminalOrderIsoLowerSet`,
  `Papers.arxiv_2107_11301.subfunctorPosetTerminalOrderIsoLowerSet_himp`
- `Papers.arxiv_2107_11301.PosetElements`,
  `Papers.arxiv_2107_11301.PosetElements.equivFunctorElements`,
  `Papers.arxiv_2107_11301.PosetElements.equivalenceElementsOp`,
  `Papers.arxiv_2107_11301.subfunctorOfLowerSetElements`,
  `Papers.arxiv_2107_11301.subfunctorOrderIsoLowerSetElements`,
  `Papers.arxiv_2107_11301.elemDownSubfunctor`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - §4 intro & §4.1 (`\label{SetDs}`, `\label{SetD-H}`, lines 2643–2808):
    `posetTerminal`, `subfunctorPosetTerminalOrderIsoLowerSet`,
    `subfunctorPosetTerminalOrderIsoLowerSet_himp`.
  - §4.2 (`\label{SetD-defs-posets}`, lines 2820–2938): `PosetElements`,
    `subfunctorOrderIsoLowerSetElements`, `elemDownSubfunctor`,
    `subfunctorPosetTerminalOrderIsoLowerSet_elemDownSubfunctor`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory ConcreteCategory Limits Opposite

universe w u

/-! ### 1. Poset–Sieve–Downset Dictionary -/

section PosetSieveDictionary

variable (D : Type u) [Preorder D]

/-- Order isomorphism between subfunctors of the constant `PUnit` functor on `Dᵒᵈ` and
`LowerSet D`. -/
def subfunctorTerminalDualOrderIsoLowerSet :
    Subfunctor ((Functor.const Dᵒᵈ).obj PUnit.{w + 1}) ≃o LowerSet D where
  toFun G :=
    ⟨{ u : D | PUnit.unit ∈ G.obj (OrderDual.toDual u) }, fun {a b} hba ha ↦
      G.map (homOfLE (OrderDual.toDual_le_toDual.mpr hba) :
        OrderDual.toDual a ⟶ OrderDual.toDual b) ha⟩
  invFun L :=
    { obj U := { _x : PUnit.{w + 1} | OrderDual.ofDual U ∈ L }
      map f _ hx := L.lower (leOfHom f) hx }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' {G₁ G₂} :=
    ⟨fun h U _ hx ↦ h hx, fun h u hu ↦ h (OrderDual.toDual u) hu⟩

variable {D}

@[simp, grind =]
theorem mem_subfunctorTerminalDualOrderIsoLowerSet_iff
    {G : Subfunctor ((Functor.const Dᵒᵈ).obj PUnit.{w + 1})} {u : D} :
    u ∈ subfunctorTerminalDualOrderIsoLowerSet.{w} D G ↔
      PUnit.unit ∈ G.obj (OrderDual.toDual u) := Iff.rfl

@[simp, grind =]
theorem mem_subfunctorTerminalDualOrderIsoLowerSet_symm_obj_iff
    {L : LowerSet D} {U : Dᵒᵈ} {x : PUnit.{w + 1}} :
    x ∈ ((subfunctorTerminalDualOrderIsoLowerSet.{w} D).symm L).obj U ↔
      OrderDual.ofDual U ∈ L := Iff.rfl

/-- Canonical order isomorphism `Set.Iic (LowerSet.Iic u) ≃o LowerSet (Set.Iic u)` on `D`. -/
def lowerSetIicOrderIsoLowerSetIic (u : D) :
    Set.Iic (LowerSet.Iic u) ≃o LowerSet (Set.Iic u) where
  toFun S := ⟨Subtype.val ⁻¹' (S.1 : Set D), fun _ _ hba ha ↦ S.1.lower hba ha⟩
  invFun L :=
    ⟨⟨Subtype.val '' (L : Set (Set.Iic u)), fun a b hba ⟨c, hcL, hca⟩ ↦
        ⟨⟨b, ((hca ▸ hba) : b ≤ c.1).trans c.2⟩, L.lower (hca ▸ hba) hcL, rfl⟩⟩,
      Set.mem_Iic.mpr fun _ ⟨c, _, hc⟩ ↦ hc ▸ c.2⟩
  left_inv S := Subtype.ext <| SetLike.ext fun v ↦ by
    change v ∈ Subtype.val '' (Subtype.val ⁻¹' (S.1 : Set D)) ↔ v ∈ S.1
    rw [Set.mem_image]
    exact ⟨fun ⟨c, hc, hcv⟩ ↦ hcv ▸ hc, fun hv ↦ ⟨⟨v, S.2 hv⟩, hv, rfl⟩⟩
  right_inv L := SetLike.ext fun ⟨v, hv⟩ ↦ by
    change (⟨v, hv⟩ : Set.Iic u) ∈ Subtype.val ⁻¹' (Subtype.val '' (L : Set (Set.Iic u))) ↔
      (⟨v, hv⟩ : Set.Iic u) ∈ L
    rw [Set.preimage_image_eq _ Subtype.val_injective]
    rfl
  map_rel_iff' {S₁ S₂} :=
    ⟨fun h v hv ↦ h (show (⟨v, S₁.2 hv⟩ : Set.Iic u) ∈ Subtype.val ⁻¹' (S₁.1 : Set D) from hv),
      fun h _ hv ↦ h hv⟩

end PosetSieveDictionary

namespace PosetSieve
section Preorder
variable {D : Type u} [Preorder D]

/-- Downset associated to a sieve `S : Sieve u` on a preorder `D`. -/
def toLowerSet (u : D) (S : Sieve u) : LowerSet D where
  carrier := { v : D | ∃ h : v ≤ u, S (homOfLE h) }
  lower' := fun {_ _} hba ⟨ha, hSa⟩ ↦ ⟨hba.trans ha, by
    simpa [Subsingleton.elim (homOfLE hba ≫ homOfLE ha) (homOfLE (hba.trans ha))] using
      S.downward_closed hSa (homOfLE hba)⟩

@[simp, grind =]
theorem mem_toLowerSet_iff {u v : D} {S : Sieve u} :
    v ∈ toLowerSet u S ↔ ∃ h : v ≤ u, S (homOfLE h) := Iff.rfl

theorem toLowerSet_le_Iic {u : D} (S : Sieve u) : toLowerSet u S ≤ LowerSet.Iic u :=
  fun _ ⟨h, _⟩ ↦ h

@[simp]
theorem toLowerSet_top (u : D) : toLowerSet u (⊤ : Sieve u) = LowerSet.Iic u :=
  SetLike.ext fun _ ↦ by
    rw [mem_toLowerSet_iff, LowerSet.mem_Iic_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩

theorem toLowerSet_pullback {u v : D} (hvu : v ≤ u) (S : Sieve u) :
    toLowerSet v (S.pullback (homOfLE hvu)) = toLowerSet u S ⊓ LowerSet.Iic v := by
  refine SetLike.ext fun w ↦ ?_
  rw [mem_toLowerSet_iff, LowerSet.mem_inf_iff, mem_toLowerSet_iff, LowerSet.mem_Iic_iff]
  refine ⟨fun ⟨hwv, hmem⟩ ↦ ?_, fun ⟨⟨hwu, hmem⟩, hwv⟩ ↦ ⟨hwv, ?_⟩⟩
  · change S (homOfLE hwv ≫ homOfLE hvu) at hmem
    rw [Subsingleton.elim (homOfLE hwv ≫ homOfLE hvu) (homOfLE (hwv.trans hvu))] at hmem
    exact ⟨⟨hwv.trans hvu, hmem⟩, hwv⟩
  · change S (homOfLE hwv ≫ homOfLE hvu)
    rwa [Subsingleton.elim (homOfLE hwv ≫ homOfLE hvu) (homOfLE hwu)]

/-- Sieve on `u : D` cut out by a lower set `L : LowerSet D`. -/
def ofLowerSet (u : D) (L : LowerSet D) : Sieve u where
  arrows v _ := v ∈ L
  downward_closed hv g := L.lower (leOfHom g) hv

@[simp, grind =]
theorem mem_ofLowerSet_iff {u v : D} {L : LowerSet D} (f : v ⟶ u) :
    ofLowerSet u L f ↔ v ∈ L := Iff.rfl

@[simp]
theorem ofLowerSet_inf_Iic {v : D} (L : LowerSet D) :
    ofLowerSet v (L ⊓ LowerSet.Iic v) = ofLowerSet v L :=
  Sieve.ext fun _ f ↦ ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, leOfHom f⟩⟩

theorem pullback_ofLowerSet {u v : D} (hvu : v ≤ u) (L : LowerSet D) :
    (ofLowerSet u L).pullback (homOfLE hvu) = ofLowerSet v L :=
  Sieve.ext fun _ _ ↦ Iff.rfl

theorem toLowerSet_ofLowerSet_of_le {u : D} {L : LowerSet D} (h : L ≤ LowerSet.Iic u) :
    toLowerSet u (ofLowerSet u L) = L :=
  SetLike.ext fun _ ↦ by
    rw [mem_toLowerSet_iff]
    exact ⟨fun ⟨_, hL⟩ ↦ hL, fun hL ↦ ⟨h hL, hL⟩⟩

/-- Canonical order isomorphism `Sieve u ≃o Set.Iic (LowerSet.Iic u)` on a preorder `D`. -/
def orderIsoIicLowerSet (u : D) : Sieve u ≃o Set.Iic (LowerSet.Iic u) where
  toFun S := ⟨toLowerSet u S, Set.mem_Iic.mpr (toLowerSet_le_Iic S)⟩
  invFun L := ofLowerSet u L.1
  left_inv S := Sieve.ext fun v f ↦
    ⟨fun ⟨h, hS⟩ ↦ by rwa [Subsingleton.elim f (homOfLE h)], fun hS ↦ ⟨leOfHom f, by
      rwa [Subsingleton.elim (homOfLE (leOfHom f)) f]⟩⟩
  right_inv L := Subtype.ext (toLowerSet_ofLowerSet_of_le L.2)
  map_rel_iff' {S₁ S₂} :=
    ⟨fun h v f hf ↦ by
        obtain ⟨hv, hS₂⟩ := h ⟨leOfHom f, by rwa [Subsingleton.elim (homOfLE (leOfHom f)) f]⟩
        rwa [Subsingleton.elim f (homOfLE hv)],
      fun h v ⟨hv, hS₁⟩ ↦ ⟨hv, h _ hS₁⟩⟩

@[simp, grind =]
theorem orderIsoIicLowerSet_apply {u : D} (S : Sieve u) :
    (orderIsoIicLowerSet u S).1 = toLowerSet u S := rfl

@[simp, grind =]
theorem orderIsoIicLowerSet_symm_apply {u : D} (L : Set.Iic (LowerSet.Iic u)) :
    (orderIsoIicLowerSet u).symm L = ofLowerSet u L.1 := rfl

end Preorder
end PosetSieve

/-- Grothendieck topology on a preorder `D` generated by a subset `Y : Set D` of points:
`S ∈ J u ↔ Y ∩ ↓u ⊆ S.toLowerSet`. -/
def posetGrothendieckTopologyOfSet {D : Type u} [Preorder D] (Y : Set D) :
    GrothendieckTopology D where
  sieves u := { S : Sieve u | Y ∩ Set.Iic u ⊆ (PosetSieve.toLowerSet u S : Set D) }
  top_mem' u := fun v ⟨_, hvu⟩ ↦ by
    change v ∈ PosetSieve.toLowerSet u ⊤
    rw [PosetSieve.toLowerSet_top]; exact hvu
  pullback_stable' {u v} {S} f hS := fun w ⟨hwY, hwv⟩ ↦ by
    rw [Subsingleton.elim f (homOfLE (leOfHom f)), SetLike.mem_coe,
      PosetSieve.toLowerSet_pullback (leOfHom f) S]
    exact ⟨hS ⟨hwY, hwv.trans (leOfHom f)⟩, hwv⟩
  transitive' {u} {S} hS R hR := fun v ⟨hvY, hvu⟩ ↦ by
    obtain ⟨_, hSv⟩ := hS ⟨hvY, hvu⟩
    have hvR := hR hSv ⟨hvY, Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨_, hmem⟩ := PosetSieve.mem_toLowerSet_iff.mp hvR
    change R (𝟙 v ≫ homOfLE hvu) at hmem
    rw [Category.id_comp] at hmem
    exact ⟨hvu, hmem⟩

@[simp, grind =]
theorem mem_posetGrothendieckTopologyOfSet_iff {D : Type u} [Preorder D] (Y : Set D)
    {u : D} {S : Sieve u} :
    S ∈ posetGrothendieckTopologyOfSet Y u ↔
      Y ∩ Set.Iic u ⊆ (PosetSieve.toLowerSet u S : Set D) := Iff.rfl

/-! ### 2. Poset Topos $\mathbf{Set}^{\mathbf{D}}$ and Subterminal Heyting Algebra $H$ -/

section PosetTerminal

variable (D : Type u) [Preorder D]

/-- Default terminal functor $1_{\mathbf{E}}$ of $\mathbf{E} = \mathbf{Set}^{\mathbf{D}}$
(`Dᵒᵈ ⥤ Type w` under the convention that $u \to v$ means $v \le u$). -/
@[implicit_reducible]
def posetTerminal : Dᵒᵈ ⥤ Type w := (Functor.const Dᵒᵈ).obj PUnit.{w + 1}

theorem posetTerminal_def : posetTerminal.{w} D = (Functor.const Dᵒᵈ).obj PUnit.{w + 1} := rfl

@[simp, grind =]
theorem posetTerminal_obj (U : Dᵒᵈ) : (posetTerminal.{w} D).obj U = PUnit.{w + 1} := rfl

@[simp, grind =]
theorem posetTerminal_map {U V : Dᵒᵈ} (f : U ⟶ V) :
    (posetTerminal.{w} D).map f = 𝟙 PUnit.{w + 1} := rfl

/-- Unique inhabitant of each fiber `(posetTerminal D).obj U`. -/
instance instUniquePosetTerminalObj (U : Dᵒᵈ) : Unique ((posetTerminal.{w} D).obj U) :=
  inferInstanceAs (Unique PUnit.{w + 1})

/-- `posetTerminal D` is a terminal object of `Dᵒᵈ ⥤ Type w`. -/
def posetTerminalIsTerminal : IsTerminal (posetTerminal.{w} D) :=
  Functor.isTerminalConst Dᵒᵈ Types.isTerminalPUnit

variable {D}

/-- Unique natural transformation `!_C : C ⟶ posetTerminal D` into $1_{\mathbf{E}}$. -/
def toPosetTerminal (C : Dᵒᵈ ⥤ Type w) : C ⟶ posetTerminal.{w} D where
  app _ := ↾fun _ ↦ PUnit.unit

theorem toPosetTerminal_app_apply (C : Dᵒᵈ ⥤ Type w) (U : Dᵒᵈ) (x : C.obj U) :
    (toPosetTerminal C).app U x = PUnit.unit := rfl

/-- Every functor `C : Dᵒᵈ ⥤ Type w` admits a unique morphism to `posetTerminal D`. -/
instance instUniqueHomPosetTerminal (C : Dᵒᵈ ⥤ Type w) :
    Unique (C ⟶ posetTerminal.{w} D) where
  default := toPosetTerminal C
  uniq _ := by ext; exact PUnit.ext _ _

/-- `toPosetTerminal C` is a monomorphism iff every fiber `C.obj U` is a subsingleton. -/
theorem mono_toPosetTerminal_iff_forall_subsingleton (C : Dᵒᵈ ⥤ Type w) :
    Mono (toPosetTerminal C) ↔ ∀ U : Dᵒᵈ, Subsingleton (C.obj U) := by
  rw [NatTrans.mono_iff_mono_app]
  refine ⟨fun h U ↦ ⟨fun _ _ ↦ ((mono_iff_injective _).mp (h U)) (PUnit.ext _ _)⟩, fun h U ↦ ?_⟩
  rw [mono_iff_injective]; exact fun _ _ _ ↦ @Subsingleton.elim _ (h U) _ _

variable (D)

/-- Canonical order isomorphism identifying $H = \mathsf{Subsets}(1_{\mathbf{E}})$
(`Subfunctor (posetTerminal D)`) with `LowerSet D`. -/
def subfunctorPosetTerminalOrderIsoLowerSet :
    Subfunctor (posetTerminal.{w} D) ≃o LowerSet D := subfunctorTerminalDualOrderIsoLowerSet D

theorem subfunctorPosetTerminalOrderIsoLowerSet_def :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D =
      subfunctorTerminalDualOrderIsoLowerSet.{w} D := rfl

variable {D}

@[simp, grind =]
theorem mem_subfunctorPosetTerminalOrderIsoLowerSet_iff
    {G : Subfunctor (posetTerminal.{w} D)} {u : D} :
    u ∈ subfunctorPosetTerminalOrderIsoLowerSet.{w} D G ↔
      PUnit.unit ∈ G.obj (OrderDual.toDual u) := Iff.rfl

@[simp, grind =]
theorem mem_subfunctorPosetTerminalOrderIsoLowerSet_symm_obj_iff
    {L : LowerSet D} {U : Dᵒᵈ} {x : PUnit.{w + 1}} :
    x ∈ ((subfunctorPosetTerminalOrderIsoLowerSet.{w} D).symm L).obj U ↔
      OrderDual.ofDual U ∈ L := Iff.rfl

/-- `subfunctorPosetTerminalOrderIsoLowerSet` preserves `⊤`. -/
theorem subfunctorPosetTerminalOrderIsoLowerSet_top :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D ⊤ = ⊤ :=
  map_top (subfunctorPosetTerminalOrderIsoLowerSet.{w} D)

/-- `subfunctorPosetTerminalOrderIsoLowerSet` preserves `⊥`. -/
theorem subfunctorPosetTerminalOrderIsoLowerSet_bot :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D ⊥ = ⊥ :=
  map_bot (subfunctorPosetTerminalOrderIsoLowerSet.{w} D)

/-- `subfunctorPosetTerminalOrderIsoLowerSet` preserves binary meets `⊓`. -/
theorem subfunctorPosetTerminalOrderIsoLowerSet_inf
    (G₁ G₂ : Subfunctor (posetTerminal.{w} D)) :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D (G₁ ⊓ G₂) =
      subfunctorPosetTerminalOrderIsoLowerSet.{w} D G₁ ⊓
        subfunctorPosetTerminalOrderIsoLowerSet.{w} D G₂ :=
  map_inf (subfunctorPosetTerminalOrderIsoLowerSet.{w} D) G₁ G₂

/-- `subfunctorPosetTerminalOrderIsoLowerSet` preserves binary joins `⊔`. -/
theorem subfunctorPosetTerminalOrderIsoLowerSet_sup
    (G₁ G₂ : Subfunctor (posetTerminal.{w} D)) :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D (G₁ ⊔ G₂) =
      subfunctorPosetTerminalOrderIsoLowerSet.{w} D G₁ ⊔
        subfunctorPosetTerminalOrderIsoLowerSet.{w} D G₂ :=
  map_sup (subfunctorPosetTerminalOrderIsoLowerSet.{w} D) G₁ G₂

/-- `subfunctorPosetTerminalOrderIsoLowerSet` preserves Heyting implication `⇨`. -/
theorem subfunctorPosetTerminalOrderIsoLowerSet_himp
    (G₁ G₂ : Subfunctor (posetTerminal.{w} D)) :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D (G₁ ⇨ G₂) =
      subfunctorPosetTerminalOrderIsoLowerSet.{w} D G₁ ⇨
        subfunctorPosetTerminalOrderIsoLowerSet.{w} D G₂ :=
  eq_of_forall_le_iff fun _ ↦ by
    rw [← (subfunctorPosetTerminalOrderIsoLowerSet.{w} D).symm_apply_le, le_himp_iff, le_himp_iff,
      ← (subfunctorPosetTerminalOrderIsoLowerSet.{w} D).symm_apply_le, map_inf,
      OrderIso.symm_apply_apply]

/-- `subfunctorPosetTerminalOrderIsoLowerSet` preserves Heyting pseudocomplementation `ᶜ`. -/
theorem subfunctorPosetTerminalOrderIsoLowerSet_compl
    (G : Subfunctor (posetTerminal.{w} D)) :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D Gᶜ =
      (subfunctorPosetTerminalOrderIsoLowerSet.{w} D G)ᶜ := by
  rw [← himp_bot, ← himp_bot, subfunctorPosetTerminalOrderIsoLowerSet_himp, map_bot]

end PosetTerminal

/-! ### 3. Poset of Elements $\mathsf{Po}(B)$, Inverse $\mathsf{Ob}$, and Element Downsets -/

/-- Poset of elements $\mathsf{Po}(B)$ of a functor `B : Dᵒᵈ ⥤ Type w` on a preorder `D`, ordered
by `(v, b') ≤ (u, b)` iff `v ≤ u` and `B(u → v)(b) = b'`. -/
structure PosetElements {D : Type u} [Preorder D] (B : Dᵒᵈ ⥤ Type w) where
  /-- Underlying point `u : D`. -/
  pt : D
  /-- Fiber element `b ∈ B(u)` over `pt`. -/
  val : B.obj (OrderDual.toDual pt)

namespace PosetElements
section Preorder
variable {D : Type u} [Preorder D]

/-- Extensionality for `PosetElements B` via base-point equality and `eqToHom`-transported
values. -/
theorem ext {B : Dᵒᵈ ⥤ Type w} {x y : PosetElements B} (hpt : x.pt = y.pt)
    (hval : B.map (eqToHom (congrArg OrderDual.toDual hpt)) x.val = y.val) : x = y := by
  cases x; cases y; cases hpt; simpa using hval

/-- Preorder structure on `PosetElements B`: `x ≤ y` iff there is `h : x.pt ≤ y.pt` with
`B.map (homOfLE h) y.val = x.val`. -/
instance instPreorder (B : Dᵒᵈ ⥤ Type w) : Preorder (PosetElements B) where
  le x y := ∃ h : x.pt ≤ y.pt,
    B.map (homOfLE h : OrderDual.toDual y.pt ⟶ OrderDual.toDual x.pt) y.val = x.val
  le_refl x := ⟨le_rfl, by
    rw [Subsingleton.elim
      (homOfLE (le_rfl : x.pt ≤ x.pt) : OrderDual.toDual x.pt ⟶ OrderDual.toDual x.pt) (𝟙 _)]
    simp⟩
  le_trans x y z := fun ⟨hxy, hx⟩ ⟨hyz, hy⟩ ↦ ⟨hxy.trans hyz, by
    have hcomp : (homOfLE (hxy.trans hyz) : OrderDual.toDual z.pt ⟶ OrderDual.toDual x.pt) =
        (homOfLE hyz : OrderDual.toDual z.pt ⟶ OrderDual.toDual y.pt) ≫
          (homOfLE hxy : OrderDual.toDual y.pt ⟶ OrderDual.toDual x.pt) := Subsingleton.elim _ _
    rw [hcomp, Functor.map_comp, ConcreteCategory.comp_apply, hy, hx]⟩

theorem le_def {B : Dᵒᵈ ⥤ Type w} {x y : PosetElements B} :
    x ≤ y ↔ ∃ h : x.pt ≤ y.pt,
      B.map (homOfLE h : OrderDual.toDual y.pt ⟶ OrderDual.toDual x.pt) y.val = x.val := Iff.rfl

@[simp, grind =]
theorem mk_le_mk_iff {B : Dᵒᵈ ⥤ Type w} {v u : D} {b' : B.obj (OrderDual.toDual v)}
    {b : B.obj (OrderDual.toDual u)} :
    (⟨v, b'⟩ : PosetElements B) ≤ ⟨u, b⟩ ↔
      ∃ h : v ≤ u, B.map (homOfLE h : OrderDual.toDual u ⟶ OrderDual.toDual v) b = b' := Iff.rfl

variable (B : Dᵒᵈ ⥤ Type w)

/-- Canonical bijection between `PosetElements B` and the objects of `B.Elements`. -/
def equivFunctorElements : PosetElements B ≃ B.Elements where
  toFun x := B.elementsMk (OrderDual.toDual x.pt) x.val
  invFun e := ⟨OrderDual.ofDual e.obj, e.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equivFunctorElements_def (x : PosetElements B) :
    equivFunctorElements B x = B.elementsMk (OrderDual.toDual x.pt) x.val := rfl

@[simp, grind =]
theorem equivFunctorElements_apply_obj (x : PosetElements B) :
    (equivFunctorElements B x).obj = OrderDual.toDual x.pt := rfl

@[simp, grind =]
theorem equivFunctorElements_apply_val (x : PosetElements B) :
    (equivFunctorElements B x).val = x.val := rfl

@[simp, grind =]
theorem equivFunctorElements_symm_apply (e : B.Elements) :
    (equivFunctorElements B).symm e = ⟨OrderDual.ofDual e.obj, e.val⟩ := rfl

/-- Forward functor from `PosetElements B` to `(B.Elements)ᵒᵖ`. -/
def toElementsOp : PosetElements B ⥤ (B.Elements)ᵒᵖ where
  obj x := op (equivFunctorElements B x)
  map {x y} f := (Functor.Elements.homMk
    (homOfLE (leOfHom f).choose : OrderDual.toDual y.pt ⟶ OrderDual.toDual x.pt)
    (leOfHom f).choose_spec).op
  map_id _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Subsingleton.elim _ _))
  map_comp _ _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Subsingleton.elim _ _))

/-- Inverse functor from `(B.Elements)ᵒᵖ` to `PosetElements B`. -/
def fromElementsOp : (B.Elements)ᵒᵖ ⥤ PosetElements B where
  obj e := (equivFunctorElements B).symm e.unop
  map {e₁ e₂} f :=
    have hle : OrderDual.ofDual e₁.unop.obj ≤ OrderDual.ofDual e₂.unop.obj := leOfHom f.unop.hom
    homOfLE ⟨hle, by
      change B.map (homOfLE hle : e₂.unop.obj ⟶ e₁.unop.obj) e₂.unop.val = e₁.unop.val
      rw [Subsingleton.elim (homOfLE hle : e₂.unop.obj ⟶ e₁.unop.obj) f.unop.hom]
      exact f.unop.map_val⟩

/-- Canonical equivalence of categories `PosetElements B ≌ (B.Elements)ᵒᵖ`. -/
def equivalenceElementsOp : PosetElements B ≌ (B.Elements)ᵒᵖ where
  functor := toElementsOp B
  inverse := fromElementsOp B
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun ⟨⟨_⟩⟩ ↦ Iso.refl _) fun _ ↦
    Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Subsingleton.elim _ _))

end Preorder

section PartialOrder
variable {D : Type u} [PartialOrder D]

/-- When `D` is a partial order, `PosetElements B` is a partial order. -/
instance instPartialOrder (B : Dᵒᵈ ⥤ Type w) : PartialOrder (PosetElements B) where
  __ := instPreorder B
  le_antisymm := by
    rintro ⟨u, x⟩ ⟨v, y⟩ ⟨huv, hx⟩ ⟨hvu, _⟩
    obtain rfl : u = v := le_antisymm huv hvu
    change B.map (homOfLE huv : OrderDual.toDual u ⟶ OrderDual.toDual u) y = x at hx
    rw [Subsingleton.elim (homOfLE huv : OrderDual.toDual u ⟶ OrderDual.toDual u) (𝟙 _),
      B.map_id] at hx
    simp only [ConcreteCategory.id_apply] at hx
    exact congrArg (PosetElements.mk u) hx.symm

end PartialOrder
end PosetElements

section ElementsDictionary
variable {D : Type u} [Preorder D] {B : Dᵒᵈ ⥤ Type w}

/-- Downset in `PosetElements B` associated to `A : Subfunctor B`, consisting of `(u, b)` with
`b ∈ A(u)`. -/
def subfunctorToLowerSetElements (A : Subfunctor B) : LowerSet (PosetElements B) where
  carrier := { x : PosetElements B | x.val ∈ A.obj (OrderDual.toDual x.pt) }
  lower' := fun {y x} ⟨hxy, hx⟩ hy ↦ by
    change x.val ∈ A.obj (OrderDual.toDual x.pt); rw [← hx]
    exact A.map (homOfLE hxy : OrderDual.toDual y.pt ⟶ OrderDual.toDual x.pt) hy

theorem subfunctorToLowerSetElements_def (A : Subfunctor B) :
    (subfunctorToLowerSetElements A : Set (PosetElements B)) =
      { x : PosetElements B | x.val ∈ A.obj (OrderDual.toDual x.pt) } := rfl

@[simp, grind =]
theorem mem_subfunctorToLowerSetElements_iff {A : Subfunctor B} {x : PosetElements B} :
    x ∈ subfunctorToLowerSetElements A ↔ x.val ∈ A.obj (OrderDual.toDual x.pt) := Iff.rfl

/-- Inverse operation $\mathsf{Ob}$ sending `L : LowerSet (PosetElements B)` to
`{ b ∈ B(u) | (u, b) ∈ L }`. -/
def subfunctorOfLowerSetElements (L : LowerSet (PosetElements B)) : Subfunctor B where
  obj U := { b : B.obj U | (⟨OrderDual.ofDual U, b⟩ : PosetElements B) ∈ L }
  map {U V} i b hb :=
    have hi : OrderDual.ofDual V ≤ OrderDual.ofDual U := leOfHom i
    L.lower (a := ⟨OrderDual.ofDual U, b⟩) (b := ⟨OrderDual.ofDual V, B.map i b⟩)
      ⟨hi, congrArg (fun g : U ⟶ V ↦ B.map g b) (Subsingleton.elim (homOfLE hi : U ⟶ V) i)⟩ hb

theorem subfunctorOfLowerSetElements_def (L : LowerSet (PosetElements B)) (U : Dᵒᵈ) :
    (subfunctorOfLowerSetElements L).obj U =
      { b : B.obj U | (⟨OrderDual.ofDual U, b⟩ : PosetElements B) ∈ L } := rfl

@[simp, grind =]
theorem mem_subfunctorOfLowerSetElements_iff {L : LowerSet (PosetElements B)} {u : D}
    {b : B.obj (OrderDual.toDual u)} :
    b ∈ (subfunctorOfLowerSetElements L).obj (OrderDual.toDual u) ↔
      (⟨u, b⟩ : PosetElements B) ∈ L := Iff.rfl

variable (B)

/-- Canonical order isomorphism $\mathsf{Po} / \mathsf{Ob}$ between `Subfunctor B` and
`LowerSet (PosetElements B)`. -/
def subfunctorOrderIsoLowerSetElements : Subfunctor B ≃o LowerSet (PosetElements B) where
  toFun := subfunctorToLowerSetElements
  invFun := subfunctorOfLowerSetElements
  left_inv _ := by ext; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl
  map_rel_iff' {A₁ _} :=
    ⟨fun h U b hb ↦
        h (show (⟨OrderDual.ofDual U, b⟩ : PosetElements B) ∈
            subfunctorToLowerSetElements A₁ from hb),
      fun h x hb ↦ h (OrderDual.toDual x.pt) hb⟩

theorem subfunctorOrderIsoLowerSetElements_def :
    (subfunctorOrderIsoLowerSetElements B : Subfunctor B → LowerSet (PosetElements B)) =
      subfunctorToLowerSetElements := rfl

@[simp, grind =]
theorem subfunctorOrderIsoLowerSetElements_apply (A : Subfunctor B) :
    subfunctorOrderIsoLowerSetElements B A = subfunctorToLowerSetElements A := rfl

@[simp, grind =]
theorem subfunctorOrderIsoLowerSetElements_symm_apply (L : LowerSet (PosetElements B)) :
    (subfunctorOrderIsoLowerSetElements B).symm L = subfunctorOfLowerSetElements L := rfl

end ElementsDictionary

section ElemDownSubfunctor
variable {D : Type u} [Preorder D]

/-- Principal element downset subfunctor
${\downarrow}(b \in B(u)) := \mathsf{Ob}({\downarrow}_{\mathsf{Po}(B)} \langle u, b \rangle)$. -/
def elemDownSubfunctor (B : Dᵒᵈ ⥤ Type w) (u : D) (b : B.obj (OrderDual.toDual u)) :
    Subfunctor B := (subfunctorOrderIsoLowerSetElements B).symm (LowerSet.Iic ⟨u, b⟩)

theorem elemDownSubfunctor_def (B : Dᵒᵈ ⥤ Type w) (u : D) (b : B.obj (OrderDual.toDual u)) :
    elemDownSubfunctor B u b =
      (subfunctorOrderIsoLowerSetElements B).symm (LowerSet.Iic ⟨u, b⟩) := rfl

@[simp, grind =]
theorem mem_elemDownSubfunctor_iff {B : Dᵒᵈ ⥤ Type w} {u v : D}
    {b : B.obj (OrderDual.toDual u)} {x : B.obj (OrderDual.toDual v)} :
    x ∈ (elemDownSubfunctor B u b).obj (OrderDual.toDual v) ↔
      ∃ h : v ≤ u, B.map (homOfLE h : OrderDual.toDual u ⟶ OrderDual.toDual v) b = x := Iff.rfl

/-- Every element `b ∈ B(u)` belongs to its own principal element subfunctor at `u`. -/
theorem self_mem_elemDownSubfunctor (B : Dᵒᵈ ⥤ Type w) (u : D) (b : B.obj (OrderDual.toDual u)) :
    b ∈ (elemDownSubfunctor B u b).obj (OrderDual.toDual u) :=
  mem_elemDownSubfunctor_iff.mpr ⟨le_rfl, by
    rw [Subsingleton.elim (homOfLE (le_rfl : u ≤ u) : OrderDual.toDual u ⟶ OrderDual.toDual u)
      (𝟙 _)]
    simp⟩

/-- Galois characterization: `elemDownSubfunctor B u b ≤ A` iff `b ∈ A.obj (OrderDual.toDual u)`.
-/
@[simp, grind =]
theorem elemDownSubfunctor_le_iff {B : Dᵒᵈ ⥤ Type w} {u : D} {b : B.obj (OrderDual.toDual u)}
    {A : Subfunctor B} :
    elemDownSubfunctor B u b ≤ A ↔ b ∈ A.obj (OrderDual.toDual u) := by
  rw [elemDownSubfunctor_def, (subfunctorOrderIsoLowerSetElements B).symm_apply_le,
    LowerSet.Iic_le, subfunctorOrderIsoLowerSetElements_apply,
    mem_subfunctorToLowerSetElements_iff]

/-- Every fiber `(elemDownSubfunctor B u b).obj V` has at most one element. -/
theorem subsingleton_elemDownSubfunctor_obj (B : Dᵒᵈ ⥤ Type w) (u : D)
    (b : B.obj (OrderDual.toDual u)) (V : Dᵒᵈ) :
    Subsingleton ((elemDownSubfunctor B u b).obj V) :=
  ⟨fun ⟨_, hx₁⟩ ⟨_, hx₂⟩ ↦ by
    obtain ⟨h₁, rfl⟩ := (mem_elemDownSubfunctor_iff (v := OrderDual.ofDual V)).mp hx₁
    obtain ⟨h₂, rfl⟩ := (mem_elemDownSubfunctor_iff (v := OrderDual.ofDual V)).mp hx₂
    exact Subtype.ext (congrArg (fun g ↦ B.map g b)
      (Subsingleton.elim (homOfLE h₁ : OrderDual.toDual u ⟶ V) (homOfLE h₂)))⟩

/-- Subsingleton instance on the functor fibers of `elemDownSubfunctor B u b`. -/
instance instSubsingletonElemDownSubfunctorToFunctorObj (B : Dᵒᵈ ⥤ Type w) (u : D)
    (b : B.obj (OrderDual.toDual u)) (V : Dᵒᵈ) :
    Subsingleton ((elemDownSubfunctor B u b).toFunctor.obj V) :=
  subsingleton_elemDownSubfunctor_obj B u b V

/-- `(elemDownSubfunctor B u b).toFunctor` is subterminal: `!` into `posetTerminal D` is `Mono`.
-/
instance instMonoToPosetTerminalElemDownSubfunctor (B : Dᵒᵈ ⥤ Type w) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    Mono (toPosetTerminal (elemDownSubfunctor B u b).toFunctor) :=
  (mono_toPosetTerminal_iff_forall_subsingleton _).mpr fun V ↦
    subsingleton_elemDownSubfunctor_obj B u b V

/-- On $B = 1_{\mathbf{E}}$, ${\downarrow}(* \in 1_{\mathbf{E}}(u))$ corresponds under
`subfunctorTerminalDualOrderIsoLowerSet D` to `LowerSet.Iic u`. -/
@[simp]
theorem subfunctorTerminalDualOrderIsoLowerSet_elemDownSubfunctor (u : D) :
    subfunctorTerminalDualOrderIsoLowerSet D
      (elemDownSubfunctor (posetTerminal.{w} D) u PUnit.unit) = LowerSet.Iic u :=
  SetLike.ext fun v ↦ by
    rw [mem_subfunctorTerminalDualOrderIsoLowerSet_iff, LowerSet.mem_Iic_iff]
    exact (mem_elemDownSubfunctor_iff (B := posetTerminal.{w} D)).trans
      ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, PUnit.ext _ _⟩⟩

/-- Equivalence form on `subfunctorPosetTerminalOrderIsoLowerSet`:
${\downarrow}(* \in 1_{\mathbf{E}}(u))$ maps to `LowerSet.Iic u`. -/
@[simp]
theorem subfunctorPosetTerminalOrderIsoLowerSet_elemDownSubfunctor (u : D) :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D
      (elemDownSubfunctor (posetTerminal.{w} D) u PUnit.unit) = LowerSet.Iic u :=
  subfunctorTerminalDualOrderIsoLowerSet_elemDownSubfunctor u

end ElemDownSubfunctor

end Papers.arxiv_2107_11301
