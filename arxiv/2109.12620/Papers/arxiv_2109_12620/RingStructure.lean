module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.GroupTheory.DoubleCoset
public import Papers.arxiv_2109_12620.OrbitDecomposition

/-!
# Ring Structure on $B_n(G)$, Simplicial Ring Morphisms, and Double-Coset Multiplication

This module formalizes Section 2 (Proposition 2.17, Remark 2.18, Proposition 2.19 ``,
and the ring extension of Remark 2.12, lines 556–625 and 496) of Ibrahima Tounkara,
*Simplicial Burnside ring* (`arXiv:2109.12620`), under standard Lean axioms:

- Compatibility of `prodSimplex` with `IsDecompTriple`, inducing the commutative ring structure
  `instCommRingSimplicialBurnside` on $B_n(G)$ with identity $\pi(\mathbf{e}_n)$ (Proposition 2.17).
- Ring homomorphisms `faceRingHom j` ($j \in \{0, \dots, n\}$, corresponding to $d_1, \dots,
  d_{n+1}$) and `degeneracyRingHom i` ($i \in \{0, \dots, n\}$), together with precomposition ring
  homomorphisms `precompRingHom f hf0` along monotone $\Delta$-maps $f : [m] \to [n]$ with
  $f(0) = 0$ and their factorization into face and degeneracy ring homomorphisms (Proposition 2.17
  and Remark 2.18).
- Double-coset multiplication formula $\langle \bar{\mathcal{S}} \rangle_G \cdot
  \langle \bar{\mathcal{T}} \rangle_G = \sum_{d \in S_0 \backslash G / T_0}
  \langle \bar{\mathcal{S}} \cap {}^{g_d} \bar{\mathcal{T}} \rangle_G$ (Proposition 2.19).
- Canonical ring isomorphism `simplicialBurnsideZeroRingEquiv : SimplicialBurnside 0 G ≃+*
  BurnsideRing G` extending `simplicialBurnsideZeroAddEquiv` (Remark 2.12).

## Main declarations

- `Papers.arxiv_2109_12620.instCommRingSimplicialBurnside`: commutative ring structure on
  `SimplicialBurnside n G`.
- `Papers.arxiv_2109_12620.faceRingHom`, `Papers.arxiv_2109_12620.degeneracyRingHom`:
  face and degeneracy ring homomorphisms on $B_\bullet(G)$.
- `Papers.arxiv_2109_12620.precompSimplexFunctor`, `Papers.arxiv_2109_12620.slicePrecomp`,
  `Papers.arxiv_2109_12620.precompRingHom`, `Papers.arxiv_2109_12620.IsFaceDegRingHom`,
  `Papers.arxiv_2109_12620.IsFaceRingHomChain`,
  `Papers.arxiv_2109_12620.IsDegRingHomChain`,
  `Papers.arxiv_2109_12620.isFaceDegRingHom_precompRingHom`,
  `Papers.arxiv_2109_12620.isFaceDegRingHom_of_precompRingHom`: $\Delta$-map functoriality
  for morphisms fixing $0$ and canonical epi-mono factorization into faces and degeneracies.
- `Papers.arxiv_2109_12620.doubleCosetSliceGen`,
  `Papers.arxiv_2109_12620.sliceGen_mul_sliceGen_eq_sum_doubleCoset`,
  `Papers.arxiv_2109_12620.sliceGen_mul_sliceGen_eq_sum_doubleCoset_out`: double-coset
  multiplication formula for slice generators.
- `Papers.arxiv_2109_12620.simplicialBurnsideZeroRingEquiv`: canonical ring isomorphism
  $B_0(G) \simeq+* A(G)$.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 2):
  - Proposition 2.17 (L556–587): `IsDecompTriple.prod_left`, `IsDecompTriple.prod_right`,
    `instCommRingSimplicialBurnside`, `pi_prodSimplex`, `one_eq_pi_unitSimplex`, `faceRingHom`,
    `degeneracyRingHom`.
  - Remark 2.18 (L589–602): `precompSimplexFunctor`, `slicePrecomp`, `precompRingHom`,
    `IsFaceDegRingHom`, `IsFaceRingHomChain`, `IsDegRingHomChain`,
    `isFaceDegRingHom_precompRingHom`, `isFaceDegRingHom_of_precompRingHom`.
  - Proposition 2.19 `` (L614–625): `doubleCosetSliceGen`,
    `sliceGen_mul_sliceGen_eq_sum_doubleCoset`,
    `sliceGen_mul_sliceGen_eq_sum_doubleCoset_out`.
  - Remark 2.12 `` (L496): `simplicialBurnsideZeroRingEquiv`.

## Formalization notes

- Remark 2.18 (L589–602): a monotone map $f : [m] \to [n]$ induces $f^* : \mathcal{C}_n^G \to
  \mathcal{C}_m^G$ contravariantly via precomposition; as with $d_0$ in Proposition 2.13,
  $f^*$ descends to $B_n(G) \to B_m(G)$ when $f(0) = 0$ (equivalently $0 \in \mathrm{im}(f)$).
  Accordingly `precompRingHom` carries the hypothesis `f.toOrderHom 0 = 0`, and
  `isFaceDegRingHom_precompRingHom` gives its canonical epi-mono factorization
  `φDegs.comp φFaces` (`IsDegRingHomChain` after `IsFaceRingHomChain`) with strictly increasing
  face indices $0 < i_1 < \dots < i_h \le n$ (`[n] \setminus \mathrm{im}(f)`), strictly
  increasing degeneracy indices $0 \le j_1 < \dots < j_k < m$ where $f$ does not increase, and
  length identity $m + h - k = n$.
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory
open scoped Pointwise Papers.arxiv_2109_12620

universe u

/-- Scoped `Fintype` instance on double coset quotients for a finite group $G$. -/
noncomputable scoped instance instFintypeDoubleCosetQuotient {G : Type*} [Group G] [Finite G]
    (H K : Set G) : Fintype (DoubleCoset.Quotient H K) :=
  let _ : Finite (DoubleCoset.Quotient H K) :=
    Finite.of_surjective (Quotient.mk (DoubleCoset.setoid H K)) fun q ↦
      Quotient.inductionOn q fun g ↦ ⟨g, rfl⟩
  Fintype.ofFinite _

section Helpers

private lemma action_hom_ext {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    {f g : A ⟶ B} (h : ∀ x : A.V, f.hom x = g.hom x) : f = g :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

private lemma action_hom_smul {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    (φ : A ⟶ B) (g : G) (a : A.V) : φ.hom (g • a) = g • φ.hom a :=
  ConcreteCategory.congr_hom (φ.comm g) a

private lemma natTrans_ext_val {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    {α β : X ⟶ Y}
    (h : ∀ (i : Fin (n + 1)) (x : (X.obj i).V), (α.app i).hom x = (β.app i).hom x) : α = β :=
  NatTrans.ext (funext fun i ↦ action_hom_ext (h i))

private lemma map_comp_hom_apply {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) (x : (X.obj i).V) :
    (X.map (homOfLE hjk)).hom ((X.map (homOfLE hij)).hom x) =
      (X.map (homOfLE (hij.trans hjk))).hom x := by
  have hc : homOfLE hij ≫ homOfLE hjk = homOfLE (hij.trans hjk) := Subsingleton.elim _ _
  have h := congrArg (fun φ : X.obj i ⟶ X.obj k ↦ φ.hom x)
    (X.map_comp (homOfLE hij) (homOfLE hjk))
  rw [← hc]; exact h.symm

private lemma isCompl_preimage {α β : Type*} (f : α → β) {S T : Set β} (hc : IsCompl S T) :
    IsCompl (f ⁻¹' S) (f ⁻¹' T) := by
  refine ⟨Set.disjoint_iff.mpr fun a ⟨hS, hT⟩ ↦ Set.disjoint_iff.mp hc.disjoint ⟨hS, hT⟩, ?_⟩
  rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
  intro a
  have hu : S ∪ T = Set.univ := by rw [hc.codisjoint.eq_top, Set.top_eq_univ]
  have hmem : f a ∈ S ∪ T := by rw [hu]; exact Set.mem_univ _
  exact hmem

private def prodSimplexCongr {n : ℕ} {G : Type u} [Group G] {X X' Y Y' : SimplicialGSet n G}
    (eX : X ≅ X') (eY : Y ≅ Y') : prodSimplex X Y ≅ prodSimplex X' Y' where
  hom :=
    { app := fun i ↦
        { hom := FintypeCat.homMk (Prod.map (eX.hom.app i).hom (eY.hom.app i).hom)
          comm := fun g ↦ FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
            Prod.ext (action_hom_smul (eX.hom.app i) g x)
              (action_hom_smul (eY.hom.app i) g y) }
      naturality := fun _ _ f ↦ action_hom_ext fun ⟨x, y⟩ ↦
        Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.hom.naturality f)) x)
          (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.hom.naturality f)) y) }
  inv :=
    { app := fun i ↦
        { hom := FintypeCat.homMk (Prod.map (eX.inv.app i).hom (eY.inv.app i).hom)
          comm := fun g ↦ FintypeCat.hom_ext _ _ fun ⟨x, y⟩ ↦
            Prod.ext (action_hom_smul (eX.inv.app i) g x)
              (action_hom_smul (eY.inv.app i) g y) }
      naturality := fun _ _ f ↦ action_hom_ext fun ⟨x, y⟩ ↦
        Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.inv.naturality f)) x)
          (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.inv.naturality f)) y) }
  hom_inv_id := natTrans_ext_val fun i ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.hom_inv_id_app i)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.hom_inv_id_app i)) y)
  inv_hom_id := natTrans_ext_val fun i ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eX.inv_hom_id_app i)) x)
      (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (eY.inv_hom_id_app i)) y)

private def prodSimplexCommIso {n : ℕ} {G : Type u} [Group G] (X Y : SimplicialGSet n G) :
    prodSimplex X Y ≅ prodSimplex Y X where
  hom := { app := fun _ ↦ { hom := FintypeCat.homMk Prod.swap, comm := fun _ ↦ rfl } }
  inv := { app := fun _ ↦ { hom := FintypeCat.homMk Prod.swap, comm := fun _ ↦ rfl } }
  hom_inv_id := natTrans_ext_val fun _ ⟨_, _⟩ ↦ rfl
  inv_hom_id := natTrans_ext_val fun _ ⟨_, _⟩ ↦ rfl

private def prodSimplexAssocIso {n : ℕ} {G : Type u} [Group G] (X Y Z : SimplicialGSet n G) :
    prodSimplex (prodSimplex X Y) Z ≅ prodSimplex X (prodSimplex Y Z) where
  hom := { app := fun _ ↦ { hom := FintypeCat.homMk (Equiv.prodAssoc _ _ _),
                            comm := fun _ ↦ rfl } }
  inv := { app := fun _ ↦ { hom := FintypeCat.homMk (Equiv.prodAssoc _ _ _).symm,
                            comm := fun _ ↦ rfl } }
  hom_inv_id := natTrans_ext_val fun _ ⟨⟨_, _⟩, _⟩ ↦ rfl
  inv_hom_id := natTrans_ext_val fun _ ⟨_, ⟨_, _⟩⟩ ↦ rfl

private def unitSimplexProdIso {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G) :
    prodSimplex (unitSimplex n G) X ≅ X where
  hom := { app := fun _ ↦ { hom := FintypeCat.homMk Prod.snd, comm := fun _ ↦ rfl } }
  inv := { app := fun _ ↦ { hom := FintypeCat.homMk (fun x ↦ (PUnit.unit, x)),
                            comm := fun _ ↦ rfl } }
  hom_inv_id := natTrans_ext_val fun _ ⟨⟨⟩, _⟩ ↦ rfl
  inv_hom_id := natTrans_ext_val fun _ _ ↦ rfl

private noncomputable def prodPullbackFstIso {n : ℕ} {G : Type u} [Group G]
    (X Y : SimplicialGSet n G) (i : Fin (n + 1)) (S : Set (X.obj i).V)
    (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (hS' : ∀ g : G, ∀ p ∈ (Prod.fst ⁻¹' S : Set ((prodSimplex X Y).obj i).V),
      g • p ∈ (Prod.fst ⁻¹' S : Set ((prodSimplex X Y).obj i).V)) :
    prodSimplex (pullbackSimplex X i S hS) Y ≅
      pullbackSimplex (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS' :=
  let eS := pullbackSimplexObjEquiv X i S hS
  let eP := pullbackSimplexObjEquiv (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS'
  let homApp (j : Fin (n + 1)) (p : ((prodSimplex (pullbackSimplex X i S hS) Y).obj j).V) :
      ((pullbackSimplex (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS').obj j).V :=
    (eP j).symm ⟨((eS j p.1).1, p.2), mem_pullbackPred_iff.mpr fun hji ↦
      mem_pullbackPred_iff.mp (eS j p.1).2 hji⟩
  let invApp (j : Fin (n + 1))
      (q : ((pullbackSimplex (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS').obj j).V) :
      ((prodSimplex (pullbackSimplex X i S hS) Y).obj j).V :=
    ((eS j).symm ⟨(eP j q).1.1, mem_pullbackPred_iff.mpr fun hji ↦
      mem_pullbackPred_iff.mp (eP j q).2 hji⟩, (eP j q).1.2)
  have homApp_val : ∀ j p, (eP j (homApp j p)).1 = ((eS j p.1).1, p.2) := fun j p ↦
    congrArg Subtype.val ((eP j).apply_symm_apply _)
  have invApp_val : ∀ j q,
      ((eS j (invApp j q).1).1, (invApp j q).2) = (eP j q).1 := fun j q ↦
    Prod.ext (congrArg Subtype.val ((eS j).apply_symm_apply _)) rfl
  { hom :=
      { app := fun j ↦
          { hom := FintypeCat.homMk (homApp j)
            comm := fun g ↦ FintypeCat.hom_ext _ _ fun p ↦ (eP j).injective <| Subtype.ext <| by
              change (eP j (homApp j (g • p))).1 = (eP j (g • homApp j p)).1
              rw [homApp_val, pullbackSimplexObjEquiv_smul, homApp_val]
              exact Prod.ext (pullbackSimplexObjEquiv_smul X i S hS j g p.1) rfl }
        naturality := fun j₁ j₂ f ↦ action_hom_ext fun p ↦ (eP j₂).injective <| Subtype.ext <| by
          change (eP j₂ (homApp j₂ (((prodSimplex (pullbackSimplex X i S hS) Y).map f).hom p))).1 =
            (eP j₂ (((pullbackSimplex (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS').map f).hom
              (homApp j₁ p))).1
          rw [homApp_val, pullbackSimplexObjEquiv_map, homApp_val]
          exact Prod.ext (pullbackSimplexObjEquiv_map X i S hS f p.1) rfl }
    inv :=
      { app := fun j ↦
          { hom := FintypeCat.homMk (invApp j)
            comm := fun g ↦ FintypeCat.hom_ext _ _ fun q ↦ by
              have h1 := invApp_val j (g • q)
              have h2 := invApp_val j q
              apply Prod.ext
              · apply (eS j).injective; apply Subtype.ext
                calc (eS j (invApp j (g • q)).1).1 = (eP j (g • q)).1.1 := congrArg Prod.fst h1
                  _ = g • (eP j q).1.1 :=
                      congrArg Prod.fst
                        (pullbackSimplexObjEquiv_smul (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS' j
                          g q)
                  _ = g • (eS j (invApp j q).1).1 := congrArg (g • ·) (congrArg Prod.fst h2).symm
                  _ = (eS j (g • (invApp j q).1)).1 :=
                      (pullbackSimplexObjEquiv_smul X i S hS j g (invApp j q).1).symm
              · calc (invApp j (g • q)).2 = (eP j (g • q)).1.2 := congrArg Prod.snd h1
                  _ = g • (eP j q).1.2 :=
                      congrArg Prod.snd
                        (pullbackSimplexObjEquiv_smul (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS' j
                          g q)
                  _ = g • (invApp j q).2 := congrArg (g • ·) (congrArg Prod.snd h2).symm }
        naturality := fun j₁ j₂ f ↦ action_hom_ext fun q ↦ by
          have h1 := invApp_val j₂
            (((pullbackSimplex (prodSimplex X Y) i (Prod.fst ⁻¹' S) hS').map f).hom q)
          have h2 := invApp_val j₁ q
          apply Prod.ext
          · apply (eS j₂).injective; apply Subtype.ext
            calc (eS j₂ (invApp j₂ _).1).1
                = (eP j₂ _).1.1 := congrArg Prod.fst h1
              _ = (X.map f).hom (eP j₁ q).1.1 :=
                  congrArg Prod.fst (pullbackSimplexObjEquiv_map _ _ _ _ f q)
              _ = (X.map f).hom (eS j₁ (invApp j₁ q).1).1 :=
                  congrArg (X.map f).hom (congrArg Prod.fst h2).symm
              _ = (eS j₂ (((pullbackSimplex X i S hS).map f).hom (invApp j₁ q).1)).1 :=
                  (pullbackSimplexObjEquiv_map _ _ _ _ f _).symm
          · calc (invApp j₂ _).2 = (eP j₂ _).1.2 := congrArg Prod.snd h1
              _ = (Y.map f).hom (eP j₁ q).1.2 :=
                  congrArg Prod.snd (pullbackSimplexObjEquiv_map _ _ _ _ f q)
              _ = (Y.map f).hom (invApp j₁ q).2 :=
                  congrArg (Y.map f).hom (congrArg Prod.snd h2).symm }
    hom_inv_id := natTrans_ext_val fun j p ↦ by
      change invApp j (homApp j p) = p
      have h := invApp_val j (homApp j p)
      rw [homApp_val] at h
      have h1 : (invApp j (homApp j p)).1 = p.1 :=
        (eS j).injective (Subtype.ext (congrArg Prod.fst h))
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 h2
    inv_hom_id := natTrans_ext_val fun j q ↦ (eP j).injective <| Subtype.ext <| by
      change (eP j (homApp j (invApp j q))).1 = (eP j q).1
      rw [homApp_val, invApp_val] }

end Helpers

/-! ### Proposition 2.17: Commutative ring structure on $B_n(G)$ -/

section CommRingStructure

variable {n : ℕ} {G : Type u} [Group G]

/-- Proposition 2.17: Taking the Cartesian product on the right preserves decomposition triples
$\Gamma$. -/
theorem IsDecompTriple.prod_left {X A B : SimplicialGSet n G} (h : IsDecompTriple X A B)
    (Y : SimplicialGSet n G) :
    IsDecompTriple (prodSimplex X Y) (prodSimplex A Y) (prodSimplex B Y) := by
  rcases isDecompTriple_iff.mp h with ⟨i, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  have hS' : ∀ g : G, ∀ p ∈ (Prod.fst ⁻¹' S : Set ((prodSimplex X Y).obj i).V),
      g • p ∈ (Prod.fst ⁻¹' S : Set ((prodSimplex X Y).obj i).V) :=
    fun g p hp ↦ hS g p.1 hp
  have hT' : ∀ g : G, ∀ p ∈ (Prod.fst ⁻¹' T : Set ((prodSimplex X Y).obj i).V),
      g • p ∈ (Prod.fst ⁻¹' T : Set ((prodSimplex X Y).obj i).V) :=
    fun g p hp ↦ hT g p.1 hp
  exact isDecompTriple_iff.mpr ⟨i, Prod.fst ⁻¹' S, Prod.fst ⁻¹' T,
    isDecompAt_iff.mpr ⟨hS', hT', isCompl_preimage Prod.fst hc,
      ⟨(prodSimplexCongr eA (Iso.refl Y)).trans (prodPullbackFstIso X Y i S hS hS')⟩,
      ⟨(prodSimplexCongr eB (Iso.refl Y)).trans (prodPullbackFstIso X Y i T hT hT')⟩⟩⟩

/-- Taking the Cartesian product on the left preserves decomposition triples $\Gamma$. -/
theorem IsDecompTriple.prod_right (X : SimplicialGSet n G) {Y A B : SimplicialGSet n G}
    (h : IsDecompTriple Y A B) :
    IsDecompTriple (prodSimplex X Y) (prodSimplex X A) (prodSimplex X B) :=
  (h.prod_left X).congr ⟨prodSimplexCommIso Y X⟩ ⟨prodSimplexCommIso A X⟩
    ⟨prodSimplexCommIso B X⟩

/-- Additive endomorphism of `SimplicialBurnside n G` given by left multiplication with $X$. -/
noncomputable def mulAddHomLeft (X : SimplicialGSet n G) :
    SimplicialBurnside n G →+ SimplicialBurnside n G :=
  liftAddMonoidHom (fun Y ↦ pi (prodSimplex X Y))
    (fun ⟨eY⟩ ↦ pi_of_iso ⟨prodSimplexCongr (Iso.refl X) eY⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.prod_right X))

lemma mulAddHomLeft_pi (X Y : SimplicialGSet n G) :
    mulAddHomLeft X (pi Y) = pi (prodSimplex X Y) := by
  rw [mulAddHomLeft]
  exact liftAddMonoidHom_pi (fun Y ↦ pi (prodSimplex X Y))
    (fun ⟨eY⟩ ↦ pi_of_iso ⟨prodSimplexCongr (Iso.refl X) eY⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.prod_right X)) Y

/-- Bilinear multiplication homomorphism on `SimplicialBurnside n G` induced by `prodSimplex`. -/
noncomputable def mulAddHom :
    SimplicialBurnside n G →+ (SimplicialBurnside n G →+ SimplicialBurnside n G) :=
  liftAddMonoidHom mulAddHomLeft
    (fun ⟨eX⟩ ↦ ext_pi fun Y ↦ by
      rw [mulAddHomLeft_pi, mulAddHomLeft_pi]
      exact pi_of_iso ⟨prodSimplexCongr eX (Iso.refl Y)⟩)
    (fun {X A B} h ↦ ext_pi fun Y ↦ by
      simp only [AddMonoidHom.add_apply, mulAddHomLeft_pi]
      exact pi_eq_add_of_isDecompTriple (h.prod_left Y))

lemma mulAddHom_pi_pi (X Y : SimplicialGSet n G) :
    mulAddHom (pi X) (pi Y) = pi (prodSimplex X Y) := by
  rw [mulAddHom]
  have h1 := liftAddMonoidHom_pi mulAddHomLeft
    (fun ⟨eX⟩ ↦ ext_pi fun Z ↦ by
      rw [mulAddHomLeft_pi, mulAddHomLeft_pi]
      exact pi_of_iso ⟨prodSimplexCongr eX (Iso.refl Z)⟩)
    (fun {A B C} h ↦ ext_pi fun Z ↦ by
      simp only [AddMonoidHom.add_apply, mulAddHomLeft_pi]
      exact pi_eq_add_of_isDecompTriple (h.prod_left Z)) X
  exact (DFunLike.congr_fun h1 (pi Y)).trans (mulAddHomLeft_pi X Y)

noncomputable instance instMulSimplicialBurnside : Mul (SimplicialBurnside n G) :=
  ⟨fun x y ↦ mulAddHom x y⟩

noncomputable instance instOneSimplicialBurnside : One (SimplicialBurnside n G) :=
  ⟨pi (unitSimplex n G)⟩

lemma mulAddHom_assoc (a b c : SimplicialBurnside n G) :
    mulAddHom (mulAddHom a b) c = mulAddHom a (mulAddHom b c) := by
  induction a using SimplicialBurnside.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | neg _ ha => simp only [map_neg, AddMonoidHom.neg_apply, ha]
  | add _ _ ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  | pi_mem X =>
    induction b using SimplicialBurnside.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | neg _ hb => simp only [map_neg, AddMonoidHom.neg_apply, hb]
    | add _ _ hb₁ hb₂ => simp only [map_add, AddMonoidHom.add_apply, hb₁, hb₂]
    | pi_mem Y =>
      induction c using SimplicialBurnside.induction_on with
      | zero => simp only [map_zero]
      | neg _ hc => simp only [map_neg, hc]
      | add _ _ hc₁ hc₂ => simp only [map_add, hc₁, hc₂]
      | pi_mem Z =>
        rw [mulAddHom_pi_pi, mulAddHom_pi_pi, mulAddHom_pi_pi, mulAddHom_pi_pi]
        exact pi_congr (prodSimplexAssocIso X Y Z)

lemma mulAddHom_one_mul (a : SimplicialBurnside n G) :
    mulAddHom (pi (unitSimplex n G)) a = a := by
  induction a using SimplicialBurnside.induction_on with
  | zero => simp only [map_zero]
  | neg _ ha => simp only [map_neg, ha]
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | pi_mem X => rw [mulAddHom_pi_pi]; exact pi_congr (unitSimplexProdIso X)

lemma mulAddHom_mul_one (a : SimplicialBurnside n G) :
    mulAddHom a (pi (unitSimplex n G)) = a := by
  induction a using SimplicialBurnside.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | neg _ ha => simp only [map_neg, AddMonoidHom.neg_apply, ha]
  | add _ _ ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  | pi_mem X =>
    rw [mulAddHom_pi_pi]
    exact pi_congr ((prodSimplexCommIso X (unitSimplex n G)).trans (unitSimplexProdIso X))

lemma mulAddHom_comm (a b : SimplicialBurnside n G) : mulAddHom a b = mulAddHom b a := by
  induction a using SimplicialBurnside.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply]
  | neg _ ha => simp only [map_neg, AddMonoidHom.neg_apply, ha]
  | add _ _ ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  | pi_mem X =>
    induction b using SimplicialBurnside.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | neg _ hb => simp only [map_neg, AddMonoidHom.neg_apply, hb]
    | add _ _ hb₁ hb₂ => simp only [map_add, AddMonoidHom.add_apply, hb₁, hb₂]
    | pi_mem Y =>
      rw [mulAddHom_pi_pi, mulAddHom_pi_pi]
      exact pi_congr (prodSimplexCommIso X Y)

/-- Proposition 2.17: The pointwise product of $(n, G)$-simplices induces a commutative ring
structure on $B_n(G)$ with identity $\pi(\mathbf{e}_n)$. -/
noncomputable instance instCommRingSimplicialBurnside : CommRing (SimplicialBurnside n G) :=
  { (inferInstance : AddCommGroup (SimplicialBurnside n G)) with
    mul := (· * ·)
    one := 1
    left_distrib := fun a b c ↦ (mulAddHom a).map_add b c
    right_distrib := fun a b c ↦ DFunLike.congr_fun (mulAddHom.map_add a b) c
    zero_mul := fun a ↦ DFunLike.congr_fun (mulAddHom (G := G) (n := n)).map_zero a
    mul_zero := fun a ↦ (mulAddHom a).map_zero
    mul_assoc := mulAddHom_assoc
    one_mul := mulAddHom_one_mul
    mul_one := mulAddHom_mul_one
    mul_comm := mulAddHom_comm }

@[simp] theorem pi_prodSimplex (X Y : SimplicialGSet n G) :
    pi (prodSimplex X Y) = pi X * pi Y := by
  exact (mulAddHom_pi_pi X Y).symm

theorem one_eq_pi_unitSimplex :
    (1 : SimplicialBurnside n G) = pi (unitSimplex n G) := by rfl

end CommRingStructure

/-! ### Proposition 2.17 & Remark 2.18: Simplicial ring homomorphisms and $\Delta$-functoriality -/

section SimplicialRingHoms

variable {G : Type u} [Group G]

/-- Precomposition functor $f^* : \mathcal{C}_n^G \to \mathcal{C}_m^G$ associated to any monotone
morphism $f : [m] \to [n]$ in $\Delta$. -/
def precompSimplexFunctor {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    SimplicialGSet n G ⥤ SimplicialGSet m G where
  obj X := f.toOrderHom.monotone.functor ⋙ X
  map α := CategoryTheory.Functor.whiskerLeft f.toOrderHom.monotone.functor α

@[simp] lemma precompSimplexFunctor_obj_obj {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (X : SimplicialGSet n G)
    (k : Fin (m + 1)) :
    ((precompSimplexFunctor f).obj X).obj k = X.obj (f.toOrderHom k) := by rfl

/-- Slice map $\Pi_n(G) \to \Pi_m(G)$ induced by precomposition along a monotone map
$f : [m] \to [n]$. -/
def slicePrecomp {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (S : Slice n G) : Slice m G :=
  S.comp f.toOrderHom

@[simp] lemma slicePrecomp_apply {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (S : Slice n G) (k : Fin (m + 1)) :
    slicePrecomp f S k = S (f.toOrderHom k) := by rfl

lemma slicePrecomp_smul {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (g : G) (S : Slice n G) :
    slicePrecomp f (g • S) = g • slicePrecomp f S := by rfl

private lemma precomp_preserves_pullback_gen {m r : ℕ} (φ : Fin (m + 1) →o Fin (r + 1))
    {X : SimplicialGSet r G} {k : Fin (r + 1)} {k' : Fin (m + 1)}
    (hle : φ k' ≤ k) (hiff : ∀ t : Fin (m + 1), t ≤ k' ↔ φ t ≤ k)
    (S : Set (X.obj k).V) (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S)
    (hS' : ∀ g : G, ∀ x ∈ ((X.map (homOfLE hle)).hom ⁻¹' S),
      g • x ∈ ((X.map (homOfLE hle)).hom ⁻¹' S)) :
    Nonempty ((φ.monotone.functor ⋙ pullbackSimplex X k S hS) ≅
      pullbackSimplex (φ.monotone.functor ⋙ X) k'
        ((X.map (homOfLE hle)).hom ⁻¹' S) hS') := by
  let Y := φ.monotone.functor ⋙ X
  let S' : Set (Y.obj k').V := (X.map (homOfLE hle)).hom ⁻¹' S
  let eL := fun t ↦ pullbackSimplexObjEquiv X k S hS (φ t)
  let eR := fun t ↦ pullbackSimplexObjEquiv Y k' S' hS' t
  let homApp : ∀ t : Fin (m + 1),
      ((φ.monotone.functor ⋙ pullbackSimplex X k S hS).obj t).V →
      ((pullbackSimplex Y k' S' hS').obj t).V := fun t x ↦
    (eR t).symm ⟨(eL t x).1, mem_pullbackPred_iff.mpr fun htk' ↦ by
      have hmem := mem_pullbackPred_iff.mp (eL t x).2 ((hiff t).mp htk')
      change (X.map (homOfLE hle)).hom
        ((X.map (homOfLE (φ.monotone htk'))).hom (eL t x).1) ∈ S
      rwa [map_comp_hom_apply]⟩
  let invApp : ∀ t : Fin (m + 1),
      ((pullbackSimplex Y k' S' hS').obj t).V →
      ((φ.monotone.functor ⋙ pullbackSimplex X k S hS).obj t).V := fun t y ↦
    (eL t).symm ⟨(eR t y).1, mem_pullbackPred_iff.mpr fun htk ↦ by
      have hy := mem_pullbackPred_iff.mp (eR t y).2 ((hiff t).mpr htk)
      change (X.map (homOfLE hle)).hom
        ((X.map (homOfLE (φ.monotone ((hiff t).mpr htk)))).hom (eR t y).1) ∈ S at hy
      rwa [map_comp_hom_apply] at hy⟩
  have homApp_val : ∀ t x, (eR t (homApp t x)).1 = (eL t x).1 := fun t x ↦
    congrArg Subtype.val ((eR t).apply_symm_apply _)
  have invApp_val : ∀ t y, (eL t (invApp t y)).1 = (eR t y).1 := fun t y ↦
    congrArg Subtype.val ((eL t).apply_symm_apply _)
  refine ⟨{
    hom :=
      { app := fun t ↦
          { hom := FintypeCat.homMk (homApp t)
            comm := fun g ↦ FintypeCat.hom_ext _ _ fun x ↦ (eR t).injective <| Subtype.ext <| by
              change (eR t (homApp t (g • x))).1 = (eR t (g • homApp t x)).1
              rw [homApp_val, pullbackSimplexObjEquiv_smul, pullbackSimplexObjEquiv_smul,
                homApp_val] }
        naturality := fun t₁ t₂ f ↦ action_hom_ext fun x ↦ (eR t₂).injective <| Subtype.ext <| by
          change (eR t₂ (homApp t₂ (((pullbackSimplex X k S hS).map
              (homOfLE (φ.monotone (leOfHom f)))).hom x))).1 =
            (eR t₂ (((pullbackSimplex Y k' S' hS').map f).hom (homApp t₁ x))).1
          rw [homApp_val, pullbackSimplexObjEquiv_map, pullbackSimplexObjEquiv_map, homApp_val]
          rfl }
    inv :=
      { app := fun t ↦
          { hom := FintypeCat.homMk (invApp t)
            comm := fun g ↦ FintypeCat.hom_ext _ _ fun y ↦ (eL t).injective <| Subtype.ext <| by
              change (eL t (invApp t (g • y))).1 = (eL t (g • invApp t y)).1
              rw [invApp_val, pullbackSimplexObjEquiv_smul, pullbackSimplexObjEquiv_smul,
                invApp_val] }
        naturality := fun t₁ t₂ f ↦ action_hom_ext fun y ↦ (eL t₂).injective <| Subtype.ext <| by
          change (eL t₂ (invApp t₂ (((pullbackSimplex Y k' S' hS').map f).hom y))).1 =
            (eL t₂ (((pullbackSimplex X k S hS).map
              (homOfLE (φ.monotone (leOfHom f)))).hom (invApp t₁ y))).1
          rw [invApp_val, pullbackSimplexObjEquiv_map, pullbackSimplexObjEquiv_map, invApp_val]
          rfl }
    hom_inv_id := natTrans_ext_val fun t x ↦ (eL t).injective <| Subtype.ext <| by
      change (eL t (invApp t (homApp t x))).1 = (eL t x).1
      rw [invApp_val, homApp_val]
    inv_hom_id := natTrans_ext_val fun t y ↦ (eR t).injective <| Subtype.ext <| by
      change (eR t (homApp t (invApp t y))).1 = (eR t y).1
      rw [homApp_val, invApp_val] }⟩

/-- Any monotone morphism $f : [m] \to [n]$ satisfying $f(0) = 0$ preserves decomposition
triples $\Gamma$. -/
theorem IsDecompTriple.precomp {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (hf0 : f.toOrderHom 0 = 0) {X A B : SimplicialGSet n G} (h : IsDecompTriple X A B) :
    IsDecompTriple ((precompSimplexFunctor f).obj X) ((precompSimplexFunctor f).obj A)
      ((precompSimplexFunctor f).obj B) := by
  classical
  rcases isDecompTriple_iff.mp h with ⟨k, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  let s : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ f.toOrderHom t ≤ k
  have hs_ne : s.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hf0]; exact Fin.zero_le k⟩⟩
  let k' : Fin (m + 1) := s.max' hs_ne
  have hk' : f.toOrderHom k' ≤ k := (Finset.mem_filter.mp (s.max'_mem hs_ne)).2
  have hiff : ∀ t : Fin (m + 1), t ≤ k' ↔ f.toOrderHom t ≤ k := fun t ↦
    ⟨fun ht ↦ (f.toOrderHom.monotone ht).trans hk',
      fun hle ↦ s.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hle⟩)⟩
  have hS' : ∀ g : G, ∀ x ∈ ((X.map (homOfLE hk')).hom ⁻¹' S),
      g • x ∈ ((X.map (homOfLE hk')).hom ⁻¹' S) :=
    fun g x hx ↦ by
      change (X.map (homOfLE hk')).hom (g • x) ∈ S; rw [action_hom_smul]; exact hS g _ hx
  have hT' : ∀ g : G, ∀ x ∈ ((X.map (homOfLE hk')).hom ⁻¹' T),
      g • x ∈ ((X.map (homOfLE hk')).hom ⁻¹' T) :=
    fun g x hx ↦ by
      change (X.map (homOfLE hk')).hom (g • x) ∈ T; rw [action_hom_smul]; exact hT g _ hx
  obtain ⟨ePA⟩ := precomp_preserves_pullback_gen f.toOrderHom hk' hiff S hS hS'
  obtain ⟨ePB⟩ := precomp_preserves_pullback_gen f.toOrderHom hk' hiff T hT hT'
  exact isDecompTriple_iff.mpr ⟨k', _, _, isDecompAt_iff.mpr ⟨hS', hT',
    isCompl_preimage (X.map (homOfLE hk')).hom hc,
    ⟨((precompSimplexFunctor f).mapIso eA).trans ePA⟩,
    ⟨((precompSimplexFunctor f).mapIso eB).trans ePB⟩⟩⟩

private noncomputable def precompAddHom {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (hf0 : f.toOrderHom 0 = 0) : SimplicialBurnside n G →+ SimplicialBurnside m G :=
  liftAddMonoidHom (fun X ↦ pi ((precompSimplexFunctor f).obj X))
    (fun ⟨e⟩ ↦ pi_of_iso ⟨(precompSimplexFunctor f).mapIso e⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.precomp f hf0))

private lemma precompAddHom_pi {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (hf0 : f.toOrderHom 0 = 0) (X : SimplicialGSet n G) :
    precompAddHom f hf0 (pi X) = pi ((precompSimplexFunctor f).obj X) := by
  rw [precompAddHom]
  exact liftAddMonoidHom_pi (fun X ↦ pi ((precompSimplexFunctor f).obj X))
    (fun ⟨e⟩ ↦ pi_of_iso ⟨(precompSimplexFunctor f).mapIso e⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.precomp f hf0)) X

/-- Remark 2.18: Ring homomorphism $B_n(G) \to B_m(G)$ induced by a monotone map
$f : [m] \to [n]$ with $f(0) = 0$. -/
noncomputable def precompRingHom {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (hf0 : f.toOrderHom 0 = 0) : SimplicialBurnside n G →+* SimplicialBurnside m G where
  toAddMonoidHom := precompAddHom f hf0
  map_one' := by
    change precompAddHom f hf0 1 = 1
    rw [one_eq_pi_unitSimplex, precompAddHom_pi, one_eq_pi_unitSimplex]
    rfl
  map_mul' a b := by
    change precompAddHom f hf0 (a * b) = precompAddHom f hf0 a * precompAddHom f hf0 b
    induction a using SimplicialBurnside.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | neg _ ha => simp only [neg_mul, map_neg, ha]
    | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
    | pi_mem X =>
      induction b using SimplicialBurnside.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | neg _ hb => simp only [mul_neg, map_neg, hb]
      | add _ _ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂]
      | pi_mem Y =>
        rw [← pi_prodSimplex, precompAddHom_pi, precompAddHom_pi, precompAddHom_pi,
          ← pi_prodSimplex]
        rfl

@[simp] lemma precompRingHom_pi {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (hf0 : f.toOrderHom 0 = 0) (X : SimplicialGSet n G) :
    precompRingHom f hf0 (pi X) = pi ((precompSimplexFunctor f).obj X) := by
  change precompAddHom f hf0 (pi X) = _
  exact precompAddHom_pi f hf0 X

lemma precompRingHom_congr {m n : ℕ} {f g : SimplexCategory.mk m ⟶ SimplexCategory.mk n}
    (h : f = g) (hf0 : f.toOrderHom 0 = 0) (hg0 : g.toOrderHom 0 = 0) :
    precompRingHom (G := G) f hf0 = precompRingHom g hg0 := by
  subst h; rfl

@[simp] lemma precompRingHom_id (n : ℕ) :
    precompRingHom (G := G) (𝟙 (SimplexCategory.mk n)) (by simp) =
      RingHom.id (SimplicialBurnside n G) := by
  refine RingHom.toAddMonoidHom_injective (ext_pi fun X ↦ ?_)
  change precompRingHom (𝟙 (SimplexCategory.mk n)) (by simp) (pi X) = pi X
  rw [precompRingHom_pi (𝟙 (SimplexCategory.mk n)) (by simp) X]
  exact pi_congr (SimplicialGSet.isoMk (fun i ↦ Iso.refl _) fun i ↦ by
    simp only [Iso.refl_hom, stepMap_def, precompSimplexFunctor]
    rfl)

lemma precompRingHom_comp {m k n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk k) (hf0 : f.toOrderHom 0 = 0)
    (g : SimplexCategory.mk k ⟶ SimplexCategory.mk n) (hg0 : g.toOrderHom 0 = 0) :
    precompRingHom (G := G) (f ≫ g) (by simp [hf0, hg0]) =
      (precompRingHom f hf0).comp (precompRingHom g hg0) := by
  refine RingHom.toAddMonoidHom_injective (ext_pi fun X ↦ ?_)
  change precompRingHom (f ≫ g) _ (pi X) = precompRingHom f hf0 (precompRingHom g hg0 (pi X))
  rw [precompRingHom_pi, precompRingHom_pi, precompRingHom_pi]; rfl

/-- Proposition 2.17: The $j$-th face homomorphism `faceHom j` ($j \in \{0, \dots, n\}$,
corresponding to $d_1, \dots, d_{n+1}$) is a ring homomorphism $B_{n+1}(G) \to+* B_n(G)$. -/
noncomputable def faceRingHom {n : ℕ} (j : Fin (n + 1)) :
    SimplicialBurnside (n + 1) G →+* SimplicialBurnside n G where
  toAddMonoidHom := faceHom j
  map_one' := by
    change faceHom j 1 = 1
    rw [one_eq_pi_unitSimplex, faceHom_pi, one_eq_pi_unitSimplex]; rfl
  map_mul' a b := by
    change faceHom j (a * b) = faceHom j a * faceHom j b
    induction a using SimplicialBurnside.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | neg _ ha => simp only [neg_mul, map_neg, ha]
    | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
    | pi_mem X =>
      induction b using SimplicialBurnside.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | neg _ hb => simp only [mul_neg, map_neg, hb]
      | add _ _ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂]
      | pi_mem Y =>
        rw [← pi_prodSimplex, faceHom_pi, faceHom_pi, faceHom_pi, ← pi_prodSimplex]; rfl

@[simp] lemma faceRingHom_toAddMonoidHom {n : ℕ} (j : Fin (n + 1)) :
    (faceRingHom (G := G) j : SimplicialBurnside (n + 1) G →+ SimplicialBurnside n G) =
      faceHom j := by rfl

@[simp] lemma faceRingHom_apply {n : ℕ} (j : Fin (n + 1)) (x : SimplicialBurnside (n + 1) G) :
    faceRingHom j x = faceHom j x := by
  exact congrArg (fun f : SimplicialBurnside (n + 1) G →+ SimplicialBurnside n G ↦ f x)
    (faceRingHom_toAddMonoidHom j)

private lemma delta_succ_zero_eq_zero {n : ℕ} (j : Fin (n + 1)) :
    (SimplexCategory.δ j.succ).toOrderHom 0 = 0 :=
  Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.pos_iff_ne_zero.mpr j.succ_ne_zero)

lemma precompRingHom_delta_succ {n : ℕ} (j : Fin (n + 1)) :
    precompRingHom (G := G) (SimplexCategory.δ j.succ)
        (by change j.succ.succAbove 0 = 0
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_iff_ne_zero.mpr j.succ_ne_zero)]
            rfl) =
      faceRingHom j := by
  refine RingHom.toAddMonoidHom_injective (ext_pi fun X ↦ ?_)
  change precompRingHom (SimplexCategory.δ j.succ) _ (pi X) = faceRingHom j (pi X)
  rw [precompRingHom_pi, faceRingHom_apply, faceHom_pi]; rfl

/-- Proposition 2.17: The $i$-th degeneracy homomorphism `degeneracyHom i` ($i \in \{0, \dots, n\}$)
is a ring homomorphism $B_n(G) \to+* B_{n+1}(G)$. -/
noncomputable def degeneracyRingHom {n : ℕ} (i : Fin (n + 1)) :
    SimplicialBurnside n G →+* SimplicialBurnside (n + 1) G where
  toAddMonoidHom := degeneracyHom i
  map_one' := by
    change degeneracyHom i 1 = 1
    rw [one_eq_pi_unitSimplex, degeneracyHom_pi, one_eq_pi_unitSimplex]; rfl
  map_mul' a b := by
    change degeneracyHom i (a * b) = degeneracyHom i a * degeneracyHom i b
    induction a using SimplicialBurnside.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | neg _ ha => simp only [neg_mul, map_neg, ha]
    | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
    | pi_mem X =>
      induction b using SimplicialBurnside.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | neg _ hb => simp only [mul_neg, map_neg, hb]
      | add _ _ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂]
      | pi_mem Y =>
        rw [← pi_prodSimplex, degeneracyHom_pi, degeneracyHom_pi, degeneracyHom_pi,
          ← pi_prodSimplex]
        rfl

@[simp] lemma degeneracyRingHom_toAddMonoidHom {n : ℕ} (i : Fin (n + 1)) :
    (degeneracyRingHom (G := G) i : SimplicialBurnside n G →+ SimplicialBurnside (n + 1) G) =
      degeneracyHom i := by rfl

@[simp] lemma degeneracyRingHom_apply {n : ℕ} (i : Fin (n + 1)) (x : SimplicialBurnside n G) :
    degeneracyRingHom i x = degeneracyHom i x := by
  exact congrArg (fun f : SimplicialBurnside n G →+ SimplicialBurnside (n + 1) G ↦ f x)
    (degeneracyRingHom_toAddMonoidHom i)

private lemma sigma_zero_eq_zero {n : ℕ} (i : Fin (n + 1)) :
    (SimplexCategory.σ i).toOrderHom 0 = 0 := by
  change i.predAbove 0 = 0
  rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]; rfl

lemma precompRingHom_sigma {n : ℕ} (i : Fin (n + 1)) :
    precompRingHom (G := G) (SimplexCategory.σ i)
        (by change i.predAbove 0 = 0; rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]; rfl) =
      degeneracyRingHom i := by
  refine RingHom.toAddMonoidHom_injective (ext_pi fun X ↦ ?_)
  change precompRingHom (SimplexCategory.σ i) _ (pi X) = degeneracyRingHom i (pi X)
  rw [precompRingHom_pi, degeneracyRingHom_apply, degeneracyHom_pi]; rfl

/-- Predicate characterizing ring homomorphisms $B_n(G) \to+* B_m(G)$ generated by face ring
homomorphisms (`faceRingHom`) and degeneracy ring homomorphisms (`degeneracyRingHom`). -/
inductive IsFaceDegRingHom :
    ∀ {n m : ℕ}, (SimplicialBurnside n G →+* SimplicialBurnside m G) → Prop
  | id (n : ℕ) : IsFaceDegRingHom (RingHom.id (SimplicialBurnside n G))
  | comp_face {n m : ℕ} (j : Fin (n + 1))
      {φ : SimplicialBurnside n G →+* SimplicialBurnside m G} :
      IsFaceDegRingHom φ → IsFaceDegRingHom (φ.comp (faceRingHom j))
  | degeneracy_comp {n m : ℕ} (i : Fin (m + 1))
      {φ : SimplicialBurnside n G →+* SimplicialBurnside m G} :
      IsFaceDegRingHom φ → IsFaceDegRingHom ((degeneracyRingHom i).comp φ)

/-- Predicate characterizing a composite of face ring homomorphisms
$d_{i_1} \circ \dots \circ d_{i_h} : B_n(G) \to+* B_r(G)$ indexed by `is = [i_1, ..., i_h]`,
with `d_{i_h}` applied first on $B_n(G)$ and `d_{i_1}` last on $B_{r+1}(G)$. -/
inductive IsFaceRingHomChain :
    ∀ {n r : ℕ}, List ℕ → (SimplicialBurnside n G →+* SimplicialBurnside r G) → Prop
  | nil (n : ℕ) : IsFaceRingHomChain [] (RingHom.id (SimplicialBurnside n G))
  | append_face {n r : ℕ} (i : Fin (n + 1)) {is : List ℕ}
      {φ : SimplicialBurnside n G →+* SimplicialBurnside r G} :
      IsFaceRingHomChain is φ → IsFaceRingHomChain (is ++ [i.1 + 1]) (φ.comp (faceRingHom i))

/-- Predicate characterizing a composite of degeneracy ring homomorphisms
$s_{j_k} \circ \dots \circ s_{j_1} : B_r(G) \to+* B_m(G)$ indexed by `js = [j_1, ..., j_k]`,
with `s_{j_1}` applied first on $B_r(G)$ and `s_{j_k}` last on $B_{m-1}(G)$. -/
inductive IsDegRingHomChain :
    ∀ {r m : ℕ}, List ℕ → (SimplicialBurnside r G →+* SimplicialBurnside m G) → Prop
  | nil (r : ℕ) : IsDegRingHomChain [] (RingHom.id (SimplicialBurnside r G))
  | degeneracy_append {r m : ℕ} (j : Fin (m + 1)) {js : List ℕ}
      {φ : SimplicialBurnside r G →+* SimplicialBurnside m G} :
      IsDegRingHomChain js φ → IsDegRingHomChain (js ++ [j.1]) ((degeneracyRingHom j).comp φ)

/-- Every chain of face ring homomorphisms satisfies `IsFaceDegRingHom`. -/
lemma IsFaceRingHomChain.isFaceDegRingHom {n r : ℕ} {is : List ℕ}
    {φ : SimplicialBurnside n G →+* SimplicialBurnside r G} (h : IsFaceRingHomChain is φ) :
    IsFaceDegRingHom φ := by
  induction h with
  | nil n => exact IsFaceDegRingHom.id n
  | append_face i _ ih => exact IsFaceDegRingHom.comp_face i ih

/-- Post-composing an `IsFaceDegRingHom` morphism with a degeneracy chain preserves
`IsFaceDegRingHom`. -/
lemma IsDegRingHomChain.comp_isFaceDegRingHom {n r m : ℕ} {js : List ℕ}
    {φ : SimplicialBurnside n G →+* SimplicialBurnside r G}
    {ψ : SimplicialBurnside r G →+* SimplicialBurnside m G}
    (hψ : IsDegRingHomChain js ψ) (hφ : IsFaceDegRingHom φ) :
    IsFaceDegRingHom (ψ.comp φ) := by
  induction hψ with
  | nil => simpa using hφ
  | degeneracy_append j _ ih =>
    rw [RingHom.comp_assoc]
    exact IsFaceDegRingHom.degeneracy_comp j ih

private lemma orderHom_eq_id_of_bijective {m : ℕ} (f : Fin (m + 1) →o Fin (m + 1))
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : ∀ x : Fin (m + 1), f x = x := by
  have hmono : StrictMono f := f.monotone.strictMono_of_injective hinj
  have hle : ∀ x : Fin (m + 1), x ≤ f x := fun x ↦ by
    induction x using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ x ih =>
      exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono x.castSucc_lt_succ)))
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hsum : ∑ x : Fin (m + 1), (f x).1 = ∑ x : Fin (m + 1), x.1 :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have heq : ∀ x ∈ (Finset.univ : Finset (Fin (m + 1))), x.1 = (f x).1 :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ ↦ Fin.le_def.mp (hle x))).mp hsum.symm
  exact fun x ↦ Fin.ext (heq x (Finset.mem_univ x)).symm

private lemma face_peel {m : ℕ} :
    ∀ (n : ℕ) (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (hf0 : f.toOrderHom 0 = 0),
      ∃ (r : ℕ) (g : SimplexCategory.mk m ⟶ SimplexCategory.mk r) (hg0 : g.toOrderHom 0 = 0)
        (ι : SimplexCategory.mk r ⟶ SimplexCategory.mk n)
        (is : List ℕ) (φFaces : SimplicialBurnside n G →+* SimplicialBurnside r G),
        Function.Surjective g.toOrderHom ∧
        Function.Injective ι.toOrderHom ∧
        f = g ≫ ι ∧
        r + is.length = n ∧
        is.Pairwise (· < ·) ∧
        (∀ i ∈ is, 0 < i ∧ i ≤ n) ∧
        (∀ i : Fin (n + 1), i.1 ∈ is ↔ ∀ x : Fin (m + 1), f.toOrderHom x ≠ i) ∧
        IsFaceRingHomChain is φFaces ∧
        precompRingHom (G := G) f hf0 = (precompRingHom (G := G) g hg0).comp φFaces := by
  intro n
  induction n with
  | zero =>
    intro f hf0
    have hsurj : Function.Surjective f.toOrderHom := fun y ↦ ⟨0, by rw [hf0, Fin.eq_zero y]⟩
    refine ⟨0, f, hf0, 𝟙 _, [], RingHom.id _, hsurj, Function.injective_id,
      (Category.comp_id f).symm, rfl, List.Pairwise.nil, by simp, fun i ↦ ?_,
      IsFaceRingHomChain.nil 0, (RingHom.comp_id _).symm⟩
    exact Iff.intro (fun h ↦ by cases h) fun h ↦
      let ⟨x, hx⟩ := hsurj i
      absurd hx (h x)
  | succ n ih =>
    intro f hf0
    by_cases hsurj : Function.Surjective f.toOrderHom
    · refine ⟨n + 1, f, hf0, 𝟙 _, [], RingHom.id _, hsurj, Function.injective_id,
        (Category.comp_id f).symm, rfl, List.Pairwise.nil, by simp, fun i ↦ ?_,
        IsFaceRingHomChain.nil (n + 1), (RingHom.comp_id _).symm⟩
      exact Iff.intro (fun h ↦ by cases h) fun h ↦
        let ⟨x, hx⟩ := hsurj i
        absurd hx (h x)
    · classical
      let S : Finset (Fin (n + 2)) :=
        Finset.univ.filter fun y ↦ ∀ x : Fin (m + 1), f.toOrderHom x ≠ y
      have hS_ne : S.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hsurj
        intro y
        have hy : y ∉ S := by rw [hne]; exact Finset.notMem_empty y
        simpa [S] using hy
      let y : Fin (n + 2) := S.max' hS_ne
      have hy_mem : y ∈ S := S.max'_mem hS_ne
      have hy_miss : ∀ x : Fin (m + 1), f.toOrderHom x ≠ y := (Finset.mem_filter.mp hy_mem).2
      have hy_max : ∀ z : Fin (n + 2), y < z → ∃ x : Fin (m + 1), f.toOrderHom x = z := by
        intro z hz
        by_contra hmiss
        have hz_mem : z ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun x hfx ↦ hmiss ⟨x, hfx⟩⟩
        exact (not_le_of_gt hz) (S.le_max' z hz_mem)
      have hy0 : y ≠ 0 := fun h0 ↦ hy_miss 0 (by rw [hf0, h0])
      let j : Fin (n + 1) := y.pred hy0
      have hj : j.succ = y := Fin.succ_pred y hy0
      have hy_val : y.1 = j.1 + 1 := by rw [← hj, Fin.val_succ]
      obtain ⟨f', hfac⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f y hy_miss
      have hfac' : f = f' ≫ SimplexCategory.δ j.succ := by rwa [hj]
      have hf'0 : f'.toOrderHom 0 = 0 := by
        have h0 := SimplexCategory.congr_toOrderHom_apply hfac' 0
        rw [hf0] at h0
        have hsucc : (SimplexCategory.δ j.succ).toOrderHom (f'.toOrderHom 0) =
            (SimplexCategory.δ j.succ).toOrderHom 0 := by
          rw [delta_succ_zero_eq_zero j]; exact h0.symm
        exact (Fin.succAboveOrderEmb j.succ).injective hsucc
      obtain ⟨r, g, hg0, ι', is', φFaces', hg_surj, hι'_inj, hf'_fac, hr_len,
        his'_pw, his'_bnd, his'_miss, hchain', hpre'⟩ := ih f' hf'0
      have hf_apply : ∀ x : Fin (m + 1), f.toOrderHom x = y.succAbove (f'.toOrderHom x) :=
        fun x ↦ SimplexCategory.congr_toOrderHom_apply hfac x
      have hge_y_hit : ∀ z : Fin (n + 1), y.1 ≤ z.1 → ∃ x : Fin (m + 1), f'.toOrderHom x = z := by
        intro z hz
        have hyz : y ≤ z.castSucc := Fin.le_def.mpr hz
        have hlt : y < z.succ := Fin.lt_def.mpr (by simp [Fin.val_succ]; omega)
        obtain ⟨x, hx⟩ := hy_max z.succ hlt
        refine ⟨x, Fin.succAbove_right_injective (p := y) ?_⟩
        rw [← hf_apply x, hx, Fin.succAbove_of_le_castSucc y z hyz]
      have his'_lt : ∀ a ∈ is', a < j.1 + 1 := by
        intro a ha
        have ha_bnd := his'_bnd a ha
        by_contra hge
        have hle : y.1 ≤ a := by omega
        let z : Fin (n + 1) := ⟨a, Nat.lt_succ_of_le ha_bnd.2⟩
        obtain ⟨x, hx⟩ := hge_y_hit z hle
        exact (his'_miss z).mp ha x hx
      refine ⟨r, g, hg0, ι' ≫ SimplexCategory.δ y, is' ++ [j.1 + 1],
        φFaces'.comp (faceRingHom j), hg_surj,
        Fin.succAbove_right_injective.comp hι'_inj, ?_, ?_, ?_, ?_, ?_,
        IsFaceRingHomChain.append_face j hchain', ?_⟩
      · rw [hfac, hf'_fac, Category.assoc]
      · rw [List.length_append, List.length_singleton]; omega
      · rw [List.pairwise_append]
        exact ⟨his'_pw, List.pairwise_singleton _ _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact his'_lt a ha⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · have hb := his'_bnd i hi; exact ⟨hb.1, Nat.le_succ_of_le hb.2⟩
        · rw [List.mem_singleton.mp hi]; exact ⟨Nat.succ_pos j.1, Nat.succ_le_of_lt j.isLt⟩
      · intro i
        rcases lt_trichotomy i y with hlt | rfl | hgt
        · have hi_lt : i.1 < n + 1 := by have : i.1 < y.1 := hlt; omega
          let z : Fin (n + 1) := ⟨i.1, hi_lt⟩
          have hz_cast : z.castSucc = i := Fin.ext rfl
          have hz_lt : z.castSucc < y := hz_cast.symm ▸ hlt
          have hne : i.1 ≠ j.1 + 1 := by have : i.1 < y.1 := hlt; omega
          rw [List.mem_append, List.mem_singleton, or_iff_left hne]
          change z.1 ∈ is' ↔ _
          rw [his'_miss z]
          constructor
          · intro h x hfx
            apply h x
            apply Fin.succAbove_right_injective (p := y)
            rw [← hf_apply x, hfx, ← hz_cast, Fin.succAbove_of_castSucc_lt y z hz_lt]
          · intro h x hx
            apply h x
            rw [hf_apply x, hx, Fin.succAbove_of_castSucc_lt y z hz_lt, hz_cast]
        · simp [hy_val, hy_miss]
        · have hnot_mem : i.1 ∉ is' ++ [j.1 + 1] := by
            rw [List.mem_append, List.mem_singleton]
            rintro (hi | hi)
            · have := his'_lt i.1 hi; have : y.1 < i.1 := hgt; omega
            · have : y.1 < i.1 := hgt; omega
          rw [iff_false_left hnot_mem]
          push Not
          exact hy_max i hgt
      · rw [precompRingHom_congr hfac' hf0 (by simp [delta_succ_zero_eq_zero, hf'0]),
          precompRingHom_comp f' hf'0 (SimplexCategory.δ j.succ) (delta_succ_zero_eq_zero j),
          precompRingHom_delta_succ j, hpre', RingHom.comp_assoc]

private lemma deg_peel {r : ℕ} :
    ∀ (m : ℕ) (g : SimplexCategory.mk m ⟶ SimplexCategory.mk r) (hg0 : g.toOrderHom 0 = 0),
      Function.Surjective g.toOrderHom →
      ∃ (js : List ℕ) (φDegs : SimplicialBurnside r G →+* SimplicialBurnside m G),
        r + js.length = m ∧
        js.Pairwise (· < ·) ∧
        (∀ j ∈ js, j < m) ∧
        (∀ j : Fin m, j.1 ∈ js ↔ g.toOrderHom j.castSucc = g.toOrderHom j.succ) ∧
        IsDegRingHomChain js φDegs ∧
        precompRingHom (G := G) g hg0 = φDegs := by
  intro m
  induction m with
  | zero =>
    intro g hg0 hsurj
    have hinj : Function.Injective g.toOrderHom := fun a b _ ↦ by
      rw [Fin.eq_zero a, Fin.eq_zero b]
    obtain rfl : r = 0 := by simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
    have hg_id : g = 𝟙 (SimplexCategory.mk 0) := SimplexCategory.hom_zero_zero g
    refine ⟨[], RingHom.id _, rfl, List.Pairwise.nil, by simp, fun j ↦ Fin.elim0 j,
      IsDegRingHomChain.nil 0, ?_⟩
    rw [precompRingHom_congr hg_id hg0 (by simp), precompRingHom_id]
  | succ m ih =>
    intro g hg0 hsurj
    by_cases hinj : Function.Injective g.toOrderHom
    · obtain rfl : m + 1 = r := by simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
      have hg_id : g = 𝟙 (SimplexCategory.mk (m + 1)) := by
        ext x; exact congrArg Fin.val (orderHom_eq_id_of_bijective g.toOrderHom hinj hsurj x)
      refine ⟨[], RingHom.id _, rfl, List.Pairwise.nil, by simp, fun j ↦ ?_,
        IsDegRingHomChain.nil (m + 1), ?_⟩
      · exact Iff.intro (fun h ↦ by cases h) fun heq ↦
          False.elim ((Fin.castSucc_lt_succ (i := j)).ne (hinj heq))
      · rw [precompRingHom_congr hg_id hg0 (by simp), precompRingHom_id]
    · classical
      let T : Finset (Fin (m + 1)) :=
        Finset.univ.filter fun j ↦ g.toOrderHom j.castSucc = g.toOrderHom j.succ
      have hT_ne : T.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hinj
        have hstrict : StrictMono g.toOrderHom := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
          have hj : j ∉ T := by rw [hne]; exact Finset.notMem_empty j
          have hne_eq : g.toOrderHom j.castSucc ≠ g.toOrderHom j.succ := by simpa [T] using hj
          exact lt_of_le_of_ne (g.toOrderHom.monotone j.castSucc_le_succ) hne_eq
        exact hstrict.injective
      let j : Fin (m + 1) := T.max' hT_ne
      have hj_mem : j ∈ T := T.max'_mem hT_ne
      have hj_eq : g.toOrderHom j.castSucc = g.toOrderHom j.succ := (Finset.mem_filter.mp hj_mem).2
      have hj_max : ∀ k : Fin (m + 1), j < k → g.toOrderHom k.castSucc ≠ g.toOrderHom k.succ := by
        intro k hk heq
        have hk_mem : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩
        exact (not_le_of_gt hk) (T.le_max' k hk_mem)
      obtain ⟨g', hfac⟩ := SimplexCategory.eq_σ_comp_of_not_injective' g j hj_eq
      have hg'0 : g'.toOrderHom 0 = 0 := by
        have h0 := SimplexCategory.congr_toOrderHom_apply hfac 0
        rw [hg0] at h0
        simpa [sigma_zero_eq_zero j] using h0.symm
      have hg'_surj : Function.Surjective g'.toOrderHom := by
        intro y
        obtain ⟨x, hx⟩ := hsurj y
        refine ⟨(SimplexCategory.σ j).toOrderHom x, ?_⟩
        have hx' := SimplexCategory.congr_toOrderHom_apply hfac x
        rw [hx] at hx'
        exact hx'.symm
      obtain ⟨js', φDegs', hr_len, hjs'_pw, hjs'_bnd, hjs'_eq, hchain', hpre'⟩ :=
        ih g' hg'0 hg'_surj
      have hpred_lt : ∀ (k : Fin m), k.1 < j.1 →
          g.toOrderHom k.castSucc.castSucc = g'.toOrderHom k.castSucc ∧
          g.toOrderHom k.castSucc.succ = g'.toOrderHom k.succ := by
        intro k hk
        have h1 : j.predAbove k.castSucc.castSucc = k.castSucc := by
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hk.le))]
          exact Fin.ext rfl
        have h2 : j.predAbove k.castSucc.succ = k.succ := by
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hk))]
          exact Fin.ext rfl
        constructor
        · have hx := SimplexCategory.congr_toOrderHom_apply hfac k.castSucc.castSucc
          change g.toOrderHom k.castSucc.castSucc = g'.toOrderHom (j.predAbove k.castSucc.castSucc)
            at hx
          rwa [h1] at hx
        · have hx := SimplexCategory.congr_toOrderHom_apply hfac k.castSucc.succ
          change g.toOrderHom k.castSucc.succ = g'.toOrderHom (j.predAbove k.castSucc.succ) at hx
          rwa [h2] at hx
      have hge_ne : ∀ (k : Fin m), j.1 ≤ k.1 → g'.toOrderHom k.castSucc ≠ g'.toOrderHom k.succ := by
        intro k hk heq
        have h1 : j.predAbove k.succ.castSucc = k.castSucc := by
          rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]
          exact Fin.ext (by simp)
        have h2 : j.predAbove k.succ.succ = k.succ := by
          rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]
          exact Fin.ext (by simp)
        have hx1 := SimplexCategory.congr_toOrderHom_apply hfac k.succ.castSucc
        have hx2 := SimplexCategory.congr_toOrderHom_apply hfac k.succ.succ
        change g.toOrderHom k.succ.castSucc = g'.toOrderHom (j.predAbove k.succ.castSucc) at hx1
        change g.toOrderHom k.succ.succ = g'.toOrderHom (j.predAbove k.succ.succ) at hx2
        rw [h1] at hx1; rw [h2] at hx2
        exact hj_max k.succ (Fin.lt_def.mpr (by simp; omega)) (by rw [hx1, hx2, heq])
      have hjs'_lt : ∀ a ∈ js', a < j.1 := by
        intro a ha
        have ha_lt : a < m := hjs'_bnd a ha
        by_contra hge
        have hle : j.1 ≤ a := by omega
        exact hge_ne ⟨a, ha_lt⟩ hle ((hjs'_eq ⟨a, ha_lt⟩).mp ha)
      refine ⟨js' ++ [j.1], (degeneracyRingHom j).comp φDegs', ?_, ?_, ?_, ?_,
        IsDegRingHomChain.degeneracy_append j hchain', ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [List.pairwise_append]
        exact ⟨hjs'_pw, List.pairwise_singleton _ _, fun a ha b hb ↦ by
          rw [List.mem_singleton.mp hb]; exact hjs'_lt a ha⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact Nat.lt_succ_of_lt (hjs'_bnd a ha)
        · rw [List.mem_singleton.mp ha]; exact j.isLt
      · intro l
        rcases lt_trichotomy l j with hlt | rfl | hgt
        · have hl_lt : l.1 < m := by have : l.1 < j.1 := hlt; have := j.isLt; omega
          let k : Fin m := ⟨l.1, hl_lt⟩
          have hk_cast : k.castSucc = l := Fin.ext rfl
          have hne : l.1 ≠ j.1 := by have : l.1 < j.1 := hlt; omega
          rw [List.mem_append, List.mem_singleton, or_iff_left hne]
          change k.1 ∈ js' ↔ _
          rw [hjs'_eq k]
          have ⟨h1, h2⟩ := hpred_lt k hlt
          rw [← hk_cast, h1, h2]
        · simp [hj_eq]
        · have hnot_mem : l.1 ∉ js' ++ [j.1] := by
            rw [List.mem_append, List.mem_singleton]
            rintro (hl | hl)
            · have := hjs'_lt l.1 hl; have : j.1 < l.1 := hgt; omega
            · have : j.1 < l.1 := hgt; omega
          rw [iff_false_left hnot_mem]
          exact hj_max l hgt
      · rw [precompRingHom_congr hfac hg0 (by simp [sigma_zero_eq_zero, hg'0]),
          precompRingHom_comp (SimplexCategory.σ j) (sigma_zero_eq_zero j) g' hg'0,
          precompRingHom_sigma j, hpre']

/-- Remark 2.18: Canonical epi-mono factorization of `precompRingHom f hf0 : B_n(G) →+* B_m(G)`
for a monotone map $f : [m] \to [n]$ with $f(0) = 0$. The face chain `φFaces` removes the strictly
increasing missing indices $0 < i_1 < \dots < i_h \le n$ in $[n] \setminus \mathrm{im}(f)$, the
degeneracy chain `φDegs` inserts the strictly increasing non-increase indices
$0 \le j_1 < \dots < j_k < m$ of $f$, and $m + h - k = n$. -/
theorem isFaceDegRingHom_precompRingHom {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (hf0 : f.toOrderHom 0 = 0) :
    ∃ (r : ℕ) (is js : List ℕ)
      (φFaces : SimplicialBurnside n G →+* SimplicialBurnside r G)
      (φDegs : SimplicialBurnside r G →+* SimplicialBurnside m G),
      m + is.length - js.length = n ∧
      is.length ≤ n ∧
      js.length ≤ m ∧
      is.Pairwise (· < ·) ∧
      (∀ i ∈ is, 0 < i ∧ i ≤ n) ∧
      (∀ i : Fin (n + 1), i.1 ∈ is ↔ ∀ x : Fin (m + 1), f.toOrderHom x ≠ i) ∧
      js.Pairwise (· < ·) ∧
      (∀ j ∈ js, j < m) ∧
      (∀ j : Fin m, j.1 ∈ js ↔ f.toOrderHom j.castSucc = f.toOrderHom j.succ) ∧
      IsFaceRingHomChain is φFaces ∧
      IsDegRingHomChain js φDegs ∧
      precompRingHom (G := G) f hf0 = φDegs.comp φFaces := by
  obtain ⟨r, g, hg0, ι, is, φFaces, hg_surj, hι_inj, hfac, hr_is,
    his_pw, his_bnd, his_miss, hF, hpre_f⟩ := face_peel (G := G) n f hf0
  obtain ⟨js, φDegs, hr_js, hjs_pw, hjs_bnd, hjs_eq, hD, hpre_g⟩ :=
    deg_peel (G := G) m g hg0 hg_surj
  refine ⟨r, is, js, φFaces, φDegs, by omega, by omega, by omega,
    his_pw, his_bnd, his_miss, hjs_pw, hjs_bnd, ?_, hF, hD, ?_⟩
  · intro j
    rw [hjs_eq j]
    have h1 := SimplexCategory.congr_toOrderHom_apply hfac j.castSucc
    have h2 := SimplexCategory.congr_toOrderHom_apply hfac j.succ
    change f.toOrderHom j.castSucc = ι.toOrderHom (g.toOrderHom j.castSucc) at h1
    change f.toOrderHom j.succ = ι.toOrderHom (g.toOrderHom j.succ) at h2
    rw [h1, h2]
    exact hι_inj.eq_iff.symm
  · rw [hpre_f, hpre_g]

/-- Corollary of `isFaceDegRingHom_precompRingHom`: every `precompRingHom` with $f(0) = 0$
satisfies `IsFaceDegRingHom`. -/
theorem isFaceDegRingHom_of_precompRingHom {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (hf0 : f.toOrderHom 0 = 0) :
    IsFaceDegRingHom (precompRingHom (G := G) f hf0) := by
  obtain ⟨r, is, js, φFaces, φDegs, -, -, -, -, -, -, -, -, -, hF, hD, heq⟩ :=
    isFaceDegRingHom_precompRingHom (G := G) f hf0
  rw [heq]
  exact hD.comp_isFaceDegRingHom hF.isFaceDegRingHom

end SimplicialRingHoms

/-! ### Proposition 2.19: Double-coset multiplication formula -/

section DoubleCosetMultiplication

variable {n : ℕ} {G : Type u} [Group G]

private lemma isConjSlice_infSlice_smul_of_doubleCoset_eq {S T : Slice n G} {g₁ g₂ : G}
    (h : DoubleCoset.mk (S 0) (T 0) g₁ = DoubleCoset.mk (S 0) (T 0) g₂) :
    IsConjSlice (infSlice S (g₁ • T)) (infSlice S (g₂ • T)) := by
  obtain ⟨s, hs, t, ht, hg⟩ := DoubleCoset.eq.mp h.symm
  refine isConjSlice_iff.mpr ⟨s⁻¹, DFunLike.ext _ _ fun i ↦ ?_⟩
  simp only [smul_slice_apply, infSlice_apply, Subgroup.smul_inf]
  have hs_inv : s⁻¹ ∈ S i := S.monotone (Fin.zero_le i) ((S 0).inv_mem hs)
  have ht_i : t ∈ T i := T.monotone (Fin.zero_le i) ht
  have hS_fix : MulAut.conj s⁻¹ • S i = S i :=
    (smul_slice_eq_self_of_mem_bot ((S 0).inv_mem hs)) |> fun heq ↦
      DFunLike.congr_fun heq i
  have hT_fix : MulAut.conj t • T i = T i :=
    (smul_slice_eq_self_of_mem_bot ht) |> fun heq ↦ DFunLike.congr_fun heq i
  have hT_conj : MulAut.conj s⁻¹ • (MulAut.conj g₁ • T i) = MulAut.conj g₂ • T i := by
    rw [← mul_smul, ← map_mul, hg]
    calc MulAut.conj (s⁻¹ * (s * g₂ * t)) • T i
        = MulAut.conj (g₂ * t) • T i := by simp [mul_assoc]
      _ = MulAut.conj g₂ • (MulAut.conj t • T i) := by rw [map_mul, mul_smul]
      _ = MulAut.conj g₂ • T i := by rw [hT_fix]
  rw [hS_fix, hT_conj]

/-- Slice generator $\langle \bar{\mathcal{S}} \cap {}^{g_d} \bar{\mathcal{T}} \rangle_G$
associated to a double coset $d = S_0 g_d T_0 \in S_0 \backslash G / T_0$. -/
noncomputable def doubleCosetSliceGen [Finite G] (S T : Slice n G) :
    DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G) → SimplicialBurnside n G :=
  Quotient.lift (fun g : G ↦ sliceGen (infSlice S (g • T))) fun _ _ hab ↦
    sliceGen_eq_of_isConjSlice
      (isConjSlice_infSlice_smul_of_doubleCoset_eq (Quotient.sound hab))

@[simp] lemma doubleCosetSliceGen_mk [Finite G] (S T : Slice n G) (g : G) :
    doubleCosetSliceGen S T (DoubleCoset.mk (S 0) (T 0) g) = sliceGen (infSlice S (g • T)) := by
  rw [doubleCosetSliceGen, Quotient.lift_mk]

lemma doubleCosetSliceGen_eq_out [Finite G] (S T : Slice n G)
    (d : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G)) :
    doubleCosetSliceGen S T d = sliceGen (infSlice S (d.out • T)) := by
  conv_lhs => rw [← Quotient.out_eq d]
  exact doubleCosetSliceGen_mk S T d.out

/-- Proposition 2.19 (``): Multiplication of slice generators expands over
$S_0 \backslash G / T_0$ as $\langle \bar{\mathcal{S}} \rangle_G \cdot
\langle \bar{\mathcal{T}} \rangle_G = \sum_{d \in S_0 \backslash G / T_0}
\langle \bar{\mathcal{S}} \cap {}^{g_d} \bar{\mathcal{T}} \rangle_G$. -/
theorem sliceGen_mul_sliceGen_eq_sum_doubleCoset [Finite G] (S T : Slice n G) :
    sliceGen S * sliceGen T =
      ∑ d : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G), doubleCosetSliceGen S T d := by
  classical
  let X := prodSimplex (quotientSimplex S) (quotientSimplex T)
  have hmul : sliceGen S * sliceGen T = pi X := by
    rw [sliceGen_def, sliceGen_def, ← pi_prodSimplex]
  rw [hmul, pi_eq_sum_stabilizerSlice X]
  let pt : G → (X.obj 0).V := fun g ↦ (((1 : G) : G ⧸ S 0), ((g : G) : G ⧸ T 0))
  let e : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G) ≃
      MulAction.orbitRel.Quotient G (X.obj 0).V :=
    { toFun := Quotient.lift (fun g : G ↦ Quotient.mk (MulAction.orbitRel G (X.obj 0).V) (pt g))
        fun a b hab ↦ Quotient.sound <| MulAction.orbitRel_apply.mpr <| by
          obtain ⟨s, hs, t, ht, hab_eq⟩ := DoubleCoset.eq.mp (Quotient.sound hab)
          refine ⟨s⁻¹, Prod.ext ?_ ?_⟩
          · change ((s⁻¹ * 1 : G) : G ⧸ S 0) = ((1 : G) : G ⧸ S 0)
            rw [mul_one, QuotientGroup.eq]
            simpa using hs
          · change ((s⁻¹ * b : G) : G ⧸ T 0) = ((a : G) : G ⧸ T 0)
            rw [hab_eq, QuotientGroup.eq]
            have hid : (s⁻¹ * (s * a * t))⁻¹ * a = t⁻¹ := by group
            rw [hid]
            exact (T 0).inv_mem ht
      invFun := Quotient.lift
        (fun p : (X.obj 0).V ↦ Quotient.liftOn₂ p.1 p.2
          (fun a b : G ↦ DoubleCoset.mk (S 0) (T 0) (a⁻¹ * b))
          fun a₁ b₁ a₂ b₂ ha hb ↦ DoubleCoset.eq.mpr <| by
            have ha' : a₁⁻¹ * a₂ ∈ S 0 := QuotientGroup.leftRel_apply.mp ha
            have hb' : b₁⁻¹ * b₂ ∈ T 0 := QuotientGroup.leftRel_apply.mp hb
            exact ⟨(a₁⁻¹ * a₂)⁻¹, (S 0).inv_mem ha', b₁⁻¹ * b₂, hb', by group⟩)
        fun p₁ p₂ hp ↦ by
          obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hp)
          change _ = _ at hg
          rcases p₁ with ⟨q₁, r₁⟩; rcases p₂ with ⟨q₂, r₂⟩
          induction q₁ using Quotient.inductionOn with | _ a₁ =>
          induction r₁ using Quotient.inductionOn with | _ b₁ =>
          induction q₂ using Quotient.inductionOn with | _ a₂ =>
          induction r₂ using Quotient.inductionOn with | _ b₂ =>
          have hq : ((g * a₂ : G) : G ⧸ S 0) = ((a₁ : G) : G ⧸ S 0) := congrArg Prod.fst hg
          have hr : ((g * b₂ : G) : G ⧸ T 0) = ((b₁ : G) : G ⧸ T 0) := congrArg Prod.snd hg
          have ha' : (g * a₂)⁻¹ * a₁ ∈ S 0 := QuotientGroup.eq.mp hq
          have hb' : (g * b₂)⁻¹ * b₁ ∈ T 0 := QuotientGroup.eq.mp hr
          exact DoubleCoset.eq.mpr ⟨(g * a₂)⁻¹ * a₁, ha', ((g * b₂)⁻¹ * b₁)⁻¹,
            (T 0).inv_mem hb', by group⟩
      left_inv := fun d ↦ Quotient.inductionOn d fun g ↦ by
        change DoubleCoset.mk (S 0) (T 0) (1⁻¹ * g) = _
        rw [inv_one, one_mul]
      right_inv := fun ω ↦ Quotient.inductionOn ω fun ⟨q, r⟩ ↦
        Quotient.inductionOn₂ q r fun a b ↦ Quotient.sound <|
          MulAction.orbitRel_apply.mpr ⟨a⁻¹, Prod.ext
            (by change ((a⁻¹ * a : G) : G ⧸ S 0) = ((1 : G) : G ⧸ S 0); simp)
            (by change ((a⁻¹ * b : G) : G ⧸ T 0) = ((a⁻¹ * b : G) : G ⧸ T 0); rfl)⟩ }
  rw [← Fintype.sum_equiv e (fun d ↦ doubleCosetSliceGen S T d)
    (fun ω ↦ sliceGen (stabilizerSlice X ω.out)) fun d ↦ ?_]
  have hd_mk : e d = Quotient.mk (MulAction.orbitRel G (X.obj 0).V) (pt d.out) := by
    conv_lhs => rw [← Quotient.out_eq d]
    rfl
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.exact (hd_mk.symm.trans (Quotient.out_eq (e d)).symm)))
  have hstab : stabilizerSlice X (pt d.out) = g • stabilizerSlice X (e d).out := by
    rw [← hg, stabilizerSlice_smul]
  have hinf : stabilizerSlice X (pt d.out) = infSlice S (d.out • T) := by
    ext i x
    rw [stabilizerSlice_apply, MulAction.mem_stabilizer_iff, infSlice_apply, Subgroup.mem_inf,
      smul_slice_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply]
    change (x • ((1 : G) : G ⧸ S i), x • ((d.out : G) : G ⧸ T i)) =
        (((1 : G) : G ⧸ S i), ((d.out : G) : G ⧸ T i)) ↔ x ∈ S i ∧ d.out⁻¹ * x * d.out ∈ T i
    rw [Prod.ext_iff]
    refine and_congr ?_ ?_
    · change ((x * 1 : G) : G ⧸ S i) = ((1 : G) : G ⧸ S i) ↔ x ∈ S i
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
    · change ((x * d.out : G) : G ⧸ T i) = ((d.out : G) : G ⧸ T i) ↔ d.out⁻¹ * x * d.out ∈ T i
      rw [QuotientGroup.eq]
      have hid : (x * d.out)⁻¹ * d.out = (d.out⁻¹ * x * d.out)⁻¹ := by group
      rw [hid, inv_mem_iff]
  rw [doubleCosetSliceGen_eq_out, ← hinf, hstab, sliceGen_smul]

/-- Double-coset product formula written directly with `Quotient.out` representatives. -/
theorem sliceGen_mul_sliceGen_eq_sum_doubleCoset_out [Finite G] (S T : Slice n G) :
    sliceGen S * sliceGen T =
      ∑ d : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G),
        sliceGen (infSlice S (d.out • T)) := by
  rw [sliceGen_mul_sliceGen_eq_sum_doubleCoset]
  exact Finset.sum_congr rfl fun d _ ↦ doubleCosetSliceGen_eq_out S T d

end DoubleCosetMultiplication

/-! ### Remark 2.12: Ring isomorphism $B_0(G) \simeq+* A(G)$ -/

section ZeroBurnsideRingEquiv

variable {G : Type u} [Group G] [Finite G]

lemma simplicialBurnsideZeroAddEquiv_pi_eq_ofMulAction (X : SimplicialGSet 0 G) :
    simplicialBurnsideZeroAddEquiv (pi X) = BurnsideRing.ofMulAction (X.obj 0).V := by
  rw [simplicialBurnsideZeroAddEquiv_pi]
  refine BurnsideRing.ext_coeff fun o ↦ ?_
  classical
  rw [BurnsideRing.coeff_sum, BurnsideRing.coeff_ofMulAction, MulAction.orbitCount_def]
  have hsum : (∑ ω : MulAction.orbitRel.Quotient G (X.obj 0).V,
      (BurnsideRing.basis (MulAction.orbitTypeOfOrbit ω)).coeff o) =
      ∑ ω : MulAction.orbitRel.Quotient G (X.obj 0).V,
        if MulAction.orbitTypeOfOrbit ω = o then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun ω _ ↦ BurnsideRing.coeff_basis (MulAction.orbitTypeOfOrbit ω) o
  rw [hsum, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Remark 2.12: Canonical ring isomorphism $B_0(G) \simeq+* A(G)$ between the $0$-simplicial
Burnside ring and the classical Burnside ring. -/
noncomputable def simplicialBurnsideZeroRingEquiv :
    SimplicialBurnside 0 G ≃+* BurnsideRing G where
  toFun := simplicialBurnsideZeroAddEquiv
  invFun := simplicialBurnsideZeroAddEquiv.symm
  left_inv := simplicialBurnsideZeroAddEquiv.left_inv
  right_inv := simplicialBurnsideZeroAddEquiv.right_inv
  map_add' := simplicialBurnsideZeroAddEquiv.map_add
  map_mul' a b := by
    induction a using SimplicialBurnside.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | neg _ ha => simp only [neg_mul, map_neg] at ha ⊢; rw [ha]
    | add _ _ ha hb => simp only [add_mul, map_add] at ha hb ⊢; rw [ha, hb]
    | pi_mem X =>
      induction b using SimplicialBurnside.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | neg _ hb => simp only [mul_neg, map_neg] at hb ⊢; rw [hb]
      | add _ _ hb₁ hb₂ => simp only [mul_add, map_add] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
      | pi_mem Y =>
        rw [← pi_prodSimplex, simplicialBurnsideZeroAddEquiv_pi_eq_ofMulAction,
          simplicialBurnsideZeroAddEquiv_pi_eq_ofMulAction,
          simplicialBurnsideZeroAddEquiv_pi_eq_ofMulAction]
        exact BurnsideRing.ofMulAction_prod (X.obj 0).V (Y.obj 0).V

lemma simplicialBurnsideZeroRingEquiv_apply (x : SimplicialBurnside 0 G) :
    simplicialBurnsideZeroRingEquiv x = simplicialBurnsideZeroAddEquiv x := by rfl

lemma simplicialBurnsideZeroRingEquiv_symm_apply (b : BurnsideRing G) :
    simplicialBurnsideZeroRingEquiv.symm b = simplicialBurnsideZeroAddEquiv.symm b := by rfl

@[simp] lemma simplicialBurnsideZeroRingEquiv_toAddEquiv :
    (simplicialBurnsideZeroRingEquiv (G := G) : SimplicialBurnside 0 G ≃+ BurnsideRing G) =
      simplicialBurnsideZeroAddEquiv := by
  ext x; rfl

@[simp] lemma simplicialBurnsideZeroRingEquiv_pi (X : SimplicialGSet 0 G) :
    simplicialBurnsideZeroRingEquiv (pi X) = BurnsideRing.ofMulAction (X.obj 0).V := by
  rw [simplicialBurnsideZeroRingEquiv_apply, simplicialBurnsideZeroAddEquiv_pi_eq_ofMulAction]

@[simp] lemma simplicialBurnsideZeroRingEquiv_sliceGen (S : Slice 0 G) :
    simplicialBurnsideZeroRingEquiv (sliceGen S) = BurnsideRing.basis (OrbitType.mk (S 0)) := by
  rw [simplicialBurnsideZeroRingEquiv_apply, simplicialBurnsideZeroAddEquiv_sliceGen]

@[simp] lemma simplicialBurnsideZeroRingEquiv_symm_basis_mk (H : Subgroup G) :
    simplicialBurnsideZeroRingEquiv.symm (BurnsideRing.basis (OrbitType.mk H)) =
      sliceGen (OrderHom.const (Fin 1) H) := by
  rw [simplicialBurnsideZeroRingEquiv_symm_apply, simplicialBurnsideZeroAddEquiv_symm_basis_mk]

end ZeroBurnsideRingEquiv

end Papers.arxiv_2109_12620
