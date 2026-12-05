module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.BurnsideModule
public import Papers.arxiv_2109_12620.GrothendieckGroup

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Orbit Decomposition, Slice Generation, and $B_0(G) \simeq_+ A(G)$

This module formalizes Section 2 (Remark 2.12 on $n = 0$, Lemma 2.15, and Corollary 2.16,
lines 496 and 516–554) of Ibrahima Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`), under
standard Lean axioms:

- Image simplex reduction `imageSimplex`, vanishing of classes with empty $0$-th level
  (`pi_eq_zero_of_isEmpty_zero`), and the equality $\pi(X) = \pi(f(X))$ (`pi_eq_pi_imageSimplex`).
- Stabilizer $n$-slice `stabilizerSlice` and the orbit decomposition formula
  $\pi(X) = \sum_{\omega \in G \backslash X_0} \langle \bar{\mathcal{G}}_f^{\omega.\mathrm{out}}
  \rangle_G$ (Lemma 2.15).
- Generation of $B_n(G)$ by the orbit slice generators $\langle o \rangle_G$
  (`closure_range_sliceOrbitGen_eq_top`, `exists_sum_sliceOrbitGen`, Corollary 2.16).
- Canonical additive group isomorphism $B_0(G) \simeq_+ A(G)$ (`simplicialBurnsideZeroAddEquiv`,
  Remark 2.12).

## Main declarations

- `Papers.arxiv_2109_12620.imageSimplex`,
  `Papers.arxiv_2109_12620.pi_eq_zero_of_isEmpty_zero`,
  `Papers.arxiv_2109_12620.pi_eq_pi_imageSimplex`: image simplex reduction.
- `Papers.arxiv_2109_12620.stabilizerSlice`,
  `Papers.arxiv_2109_12620.pi_eq_sum_stabilizerSlice`,
  `Papers.arxiv_2109_12620.closure_range_sliceOrbitGen_eq_top`,
  `Papers.arxiv_2109_12620.exists_sum_sliceOrbitGen`: orbit decomposition and slice generation.
- `Papers.arxiv_2109_12620.simplicialBurnsideZeroAddEquiv`: canonical additive isomorphism
  $B_0(G) \simeq_+ A(G)$.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 2):
  - Remark 2.12 `` (L496): `simplicialBurnsideZeroAddEquiv`.
  - Notation, Lemma 2.15 ``, and Corollary 2.16 (L516–554): `imageSimplex`,
    `pi_eq_zero_of_isEmpty_zero`, `pi_eq_pi_imageSimplex`, `stabilizerSlice`,
    `pi_eq_sum_stabilizerSlice`, `closure_range_sliceOrbitGen_eq_top`, `exists_sum_sliceOrbitGen`.

## Formalization Notes

None (uses the amended decomposition relation $\Gamma$ allowing empty summands from
`Papers/arxiv_2109_12620/Decomposition.lean`).
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory

universe u

/-- Scoped `Fintype` instance on $G$-orbit quotients of finite $G$-sets. -/
noncomputable scoped instance instFintypeMulActionOrbitQuotient {G : Type*} {α : Type*}
    [Group G] [MulAction G α] [Finite α] : Fintype (MulAction.orbitRel.Quotient G α) :=
  Fintype.ofFinite _

/-- Scoped `Fintype` instance on slice orbits $[\Pi_n(G)]$ for a finite group $G$. -/
noncomputable scoped instance instFintypeSliceOrbit {n : ℕ} {G : Type u} [Group G] [Finite G] :
    Fintype (SliceOrbit n G) :=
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

private lemma map_refl_hom_apply {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    {i : Fin (n + 1)} (h : i ≤ i) (x : (X.obj i).V) : (X.map (homOfLE h)).hom x = x := by
  have hid : homOfLE h = 𝟙 i := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id]; rfl

private noncomputable def subSimplex {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    (P : ∀ i : Fin (n + 1), Set (X.obj i).V)
    (hsmul : ∀ (i : Fin (n + 1)) (g : G), ∀ x ∈ P i, g • x ∈ P i)
    (hmap : ∀ {i j : Fin (n + 1)} (f : i ⟶ j) {x : (X.obj i).V},
      x ∈ P i → (X.map f).hom x ∈ P j) : SimplicialGSet n G where
  obj i :=
    let _ : Fintype (P i) := by classical exact Fintype.ofFinite _
    let _ : MulAction G (FintypeCat.of (P i)) :=
      { smul := fun g x ↦ ⟨g • x.1, hsmul i g x.1 x.2⟩
        one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
        mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1) }
    Action.FintypeCat.ofMulAction G (FintypeCat.of (P i))
  map f :=
    { hom := FintypeCat.homMk fun x ↦ ⟨(X.map f).hom x.1, hmap f x.2⟩
      comm := fun g ↦ FintypeCat.hom_ext _ _ fun x ↦
        Subtype.ext (action_hom_smul (X.map f) g x.1) }
  map_id i := action_hom_ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_id i)) x.1)
  map_comp f g := action_hom_ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (X.map_comp f g)) x.1)

end Helpers

/-! ### Lemma 2.15 & Corollary 2.16: Image simplex, orbit decomposition, and generation -/

section OrbitDecomposition

variable {n : ℕ} {G : Type u} [Group G]

/-- Image simplex $f(\mathcal{X}_n^f)$ obtained by restricting each level $X_i$ to the image of
$X_0$ under $X_0 \to X_i$. -/
noncomputable def imageSimplex (X : SimplicialGSet n G) : SimplicialGSet n G :=
  subSimplex X (fun i ↦ Set.range (X.map (homOfLE (Fin.zero_le i))).hom)
    (fun _ g _ ⟨x₀, hx₀⟩ ↦ ⟨g • x₀, by rw [action_hom_smul, hx₀]⟩)
    (fun f _ ⟨x₀, hx₀⟩ ↦ ⟨x₀, by
      have hc : homOfLE (Fin.zero_le _) ≫ f = homOfLE (Fin.zero_le _) := Subsingleton.elim _ _
      rw [← hx₀, ← hc, CategoryTheory.Functor.map_comp]; rfl⟩)

lemma imageSimplex_obj_V (X : SimplicialGSet n G) (i : Fin (n + 1)) :
    ↥((imageSimplex X).obj i).V =
      ↥(Set.range (X.map (homOfLE (Fin.zero_le i))).hom) := by rfl

/-- Canonical equivalence between `((imageSimplex X).obj i).V` and the image of $X_0 \to X_i$. -/
noncomputable def imageSimplexObjEquiv (X : SimplicialGSet n G) (i : Fin (n + 1)) :
    ((imageSimplex X).obj i).V ≃ Set.range (X.map (homOfLE (Fin.zero_le i))).hom := Equiv.refl _

/-- Canonical inclusion morphism from `imageSimplex X` into `X`. -/
noncomputable def imageSimplexIncl (X : SimplicialGSet n G) : imageSimplex X ⟶ X where
  app _ := { hom := FintypeCat.homMk (·.1), comm := fun _ ↦ rfl }
  naturality _ _ _ := action_hom_ext fun _ ↦ rfl

/-- Any $(n, G)$-simplex with empty $0$-th level represents $0 \in B_n(G)$. -/
theorem pi_eq_zero_of_isEmpty_zero (X : SimplicialGSet n G) (h : IsEmpty ((X.obj 0).V)) :
    pi X = 0 := by
  have hS : ∀ g : G, ∀ x ∈ (∅ : Set (X.obj 0).V), g • x ∈ (∅ : Set (X.obj 0).V) :=
    fun _ _ hx ↦ hx.elim
  have hc : IsCompl (∅ : Set (X.obj 0).V) ∅ := by
    refine ⟨Set.disjoint_iff.mpr fun _ ⟨hx, _⟩ ↦ hx, ?_⟩
    rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
    exact fun x ↦ (h.false x).elim
  let e : X ≅ pullbackSimplex X 0 ∅ hS :=
    { hom := pullbackSimplexLift 0 ∅ hS (𝟙 X) fun x ↦ (h.false x).elim
      inv := pullbackSimplexIncl X 0 ∅ hS
      hom_inv_id := pullbackSimplexLift_comp_incl 0 ∅ hS (𝟙 X) _
      inv_hom_id := natTrans_ext_val fun j x ↦ (pullbackSimplexObjEquiv X 0 ∅ hS j).injective <|
        Subtype.ext <| by
          change (pullbackSimplexObjEquiv X 0 ∅ hS j
              (((pullbackSimplexLift 0 ∅ hS (𝟙 X) _).app j).hom
                (((pullbackSimplexIncl X 0 ∅ hS).app j).hom x))).1 =
            (pullbackSimplexObjEquiv X 0 ∅ hS j x).1
          rw [pullbackSimplexLift_app_hom_val, pullbackSimplexIncl_app_hom]; rfl }
  exact left_eq_add.mp (pi_eq_add_of_isDecompTriple (isDecompTriple_iff.mpr
    ⟨0, ∅, ∅, isDecompAt_iff.mpr ⟨hS, hS, hc, ⟨e⟩, ⟨e⟩⟩⟩))

@[simp] lemma pi_emptySimplex : pi (emptySimplex n G) = 0 :=
  pi_eq_zero_of_isEmpty_zero (emptySimplex n G) ⟨fun x ↦ PEmpty.elim x⟩

private noncomputable def truncImageSimplex (X : SimplicialGSet n G) (m : ℕ) : SimplicialGSet n G :=
  subSimplex X (fun k ↦ { y | k.1 < m → y ∈ Set.range (X.map (homOfLE (Fin.zero_le k))).hom })
    (fun _ g _ hy hk ↦ let ⟨x₀, hx₀⟩ := hy hk; ⟨g • x₀, by rw [action_hom_smul, hx₀]⟩)
    (fun f _ hy hk₂ ↦
      let ⟨x₀, hx₀⟩ := hy (lt_of_le_of_lt (Fin.le_def.mp (leOfHom f)) hk₂)
      ⟨x₀, by
        have hc : homOfLE (Fin.zero_le _) ≫ f = homOfLE (Fin.zero_le _) := Subsingleton.elim _ _
        rw [← hx₀, ← hc, CategoryTheory.Functor.map_comp]; rfl⟩)

private noncomputable def truncImageEquiv (X : SimplicialGSet n G) (m : ℕ) (k : Fin (n + 1)) :
    ((truncImageSimplex X m).obj k).V ≃
      { y : (X.obj k).V // k.1 < m → y ∈ Set.range (X.map (homOfLE (Fin.zero_le k))).hom } :=
  Equiv.refl _

private lemma truncImageEquiv_smul (X : SimplicialGSet n G) (m : ℕ) (k : Fin (n + 1)) (g : G)
    (y : ((truncImageSimplex X m).obj k).V) :
    (truncImageEquiv X m k (g • y)).1 = g • (truncImageEquiv X m k y).1 := by rfl

private lemma truncImageEquiv_map (X : SimplicialGSet n G) (m : ℕ) {k₁ k₂ : Fin (n + 1)}
    (f : k₁ ⟶ k₂) (y : ((truncImageSimplex X m).obj k₁).V) :
    (truncImageEquiv X m k₂ (((truncImageSimplex X m).map f).hom y)).1 =
      (X.map f).hom (truncImageEquiv X m k₁ y).1 := by rfl

private lemma pi_truncImageSimplex_step (X : SimplicialGSet n G) {m : ℕ} (hm : m < n + 1) :
    pi (truncImageSimplex X m) = pi (truncImageSimplex X (m + 1)) := by
  let i : Fin (n + 1) := ⟨m, hm⟩; let Y := truncImageSimplex X m
  let S : Set (Y.obj i).V :=
    { y | (truncImageEquiv X m i y).1 ∈ Set.range (X.map (homOfLE (Fin.zero_le i))).hom }
  let T : Set (Y.obj i).V := Sᶜ
  have hS : ∀ g : G, ∀ y ∈ S, g • y ∈ S := by
    rintro g y ⟨x₀, hx₀⟩
    exact ⟨g • x₀, by rw [action_hom_smul, truncImageEquiv_smul, hx₀]⟩
  have hT : ∀ g : G, ∀ y ∈ T, g • y ∈ T := fun g y hy ⟨x₀, hx₀⟩ ↦ hy ⟨g⁻¹ • x₀, by
    have heq : (X.map (homOfLE (Fin.zero_le i))).hom (g⁻¹ • x₀) =
        (truncImageEquiv X m i (g⁻¹ • (g • y))).1 := by
      rw [action_hom_smul, truncImageEquiv_smul, hx₀]
    rwa [inv_smul_smul] at heq⟩
  let PA := pullbackSimplex Y i S hS; let PB := pullbackSimplex Y i T hT
  let ePA := pullbackSimplexObjEquiv Y i S hS
  let ePB := pullbackSimplexObjEquiv Y i T hT
  have hBzero : IsEmpty ((PB.obj 0).V) :=
    ⟨fun y ↦ mem_pullbackPred_iff.mp (ePB 0 y).2 (Fin.zero_le i)
      ⟨(truncImageEquiv X m 0 (ePB 0 y).1).1, rfl⟩⟩
  let homFun (k : Fin (n + 1)) (y : (PA.obj k).V) : ((truncImageSimplex X (m + 1)).obj k).V :=
    (truncImageEquiv X (m + 1) k).symm
      ⟨(truncImageEquiv X m k (ePA k y).1).1, fun hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact (truncImageEquiv X m k (ePA k y).1).2 hlt
        · obtain rfl : k = i := Fin.ext heq
          have hy := mem_pullbackPred_iff.mp (ePA i y).2 le_rfl
          rwa [map_refl_hom_apply] at hy⟩
  have hhomFun_val : ∀ k (y : (PA.obj k).V),
      (truncImageEquiv X (m + 1) k (homFun k y)).1 =
        (truncImageEquiv X m k (ePA k y).1).1 := fun _ _ ↦ rfl
  let homMor : PA ⟶ truncImageSimplex X (m + 1) :=
    { app := fun k ↦
        { hom := FintypeCat.homMk (homFun k)
          comm := fun g ↦ FintypeCat.hom_ext _ _ fun y ↦
            (truncImageEquiv X (m + 1) k).injective <| Subtype.ext <| by
              change (truncImageEquiv X (m + 1) k (homFun k (g • y))).1 =
                (truncImageEquiv X (m + 1) k (g • homFun k y)).1
              rw [truncImageEquiv_smul, hhomFun_val, hhomFun_val,
                pullbackSimplexObjEquiv_smul, truncImageEquiv_smul] }
      naturality := fun k₁ k₂ f ↦ action_hom_ext fun y ↦
        (truncImageEquiv X (m + 1) k₂).injective <| Subtype.ext <| by
          change (truncImageEquiv X (m + 1) k₂ (homFun k₂ ((PA.map f).hom y))).1 =
            (truncImageEquiv X (m + 1) k₂ (((truncImageSimplex X (m + 1)).map f).hom
              (homFun k₁ y))).1
          rw [hhomFun_val, truncImageEquiv_map, hhomFun_val, pullbackSimplexObjEquiv_map,
            truncImageEquiv_map] }
  let invPhi : truncImageSimplex X (m + 1) ⟶ Y :=
    { app := fun k ↦
        { hom := FintypeCat.homMk fun y ↦
            (truncImageEquiv X m k).symm
              ⟨(truncImageEquiv X (m + 1) k y).1,
                fun hk ↦ (truncImageEquiv X (m + 1) k y).2 (Nat.lt_succ_of_lt hk)⟩
          comm := fun _ ↦ rfl }
      naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ Subtype.ext rfl }
  have hinvPhi : ∀ y : ((truncImageSimplex X (m + 1)).obj i).V, (invPhi.app i).hom y ∈ S :=
    fun y ↦ (truncImageEquiv X (m + 1) i y).2 (Nat.lt_succ_self m)
  let invMor : truncImageSimplex X (m + 1) ⟶ PA :=
    pullbackSimplexLift i S hS invPhi hinvPhi
  have hhom_app : ∀ k (y : (PA.obj k).V), (homMor.app k).hom y = homFun k y := fun _ _ ↦ rfl
  have hinv_app : ∀ k (z : ((truncImageSimplex X (m + 1)).obj k).V),
      (ePA k ((invMor.app k).hom z)).1 = (invPhi.app k).hom z :=
    fun k z ↦ pullbackSimplexLift_app_hom_val i S hS invPhi hinvPhi k z
  have hPAiso : PA ≅ truncImageSimplex X (m + 1) :=
    { hom := homMor
      inv := invMor
      hom_inv_id := natTrans_ext_val fun k y ↦ (ePA k).injective <| Subtype.ext <|
        (truncImageEquiv X m k).injective <| Subtype.ext <| by
          change (truncImageEquiv X m k (ePA k ((invMor.app k).hom ((homMor.app k).hom y))).1).1 =
            (truncImageEquiv X m k (ePA k y).1).1
          rw [hinv_app, hhom_app]
          exact hhomFun_val k y
      inv_hom_id := natTrans_ext_val fun k y ↦ (truncImageEquiv X (m + 1) k).injective <|
        Subtype.ext <| by
          change (truncImageEquiv X (m + 1) k ((homMor.app k).hom ((invMor.app k).hom y))).1 =
            (truncImageEquiv X (m + 1) k y).1
          rw [hhom_app, hhomFun_val, hinv_app]
          rfl }
  rw [pi_eq_add_of_isDecompTriple (isDecompTriple_iff.mpr ⟨i, S, T,
      isDecompAt_iff.mpr ⟨hS, hT, isCompl_compl, ⟨Iso.refl PA⟩, ⟨Iso.refl PB⟩⟩⟩),
    pi_eq_zero_of_isEmpty_zero PB hBzero, add_zero]
  exact pi_congr hPAiso

/-- In $B_n(G)$, every simplex has the same class as its image simplex $f(\mathcal{X}_n^f)$. -/
theorem pi_eq_pi_imageSimplex (X : SimplicialGSet n G) : pi X = pi (imageSimplex X) := by
  have hstep : ∀ m : ℕ, m ≤ n + 1 → pi (truncImageSimplex X 0) = pi (truncImageSimplex X m) := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (pi_truncImageSimplex_step X hm)
  let e0 : truncImageSimplex X 0 ≅ X :=
    { hom := { app := fun _ ↦ { hom := FintypeCat.homMk (·.1), comm := fun _ ↦ rfl }
               naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
      inv := { app := fun _ ↦
                 { hom := FintypeCat.homMk fun y ↦ ⟨y, fun hk ↦ (Nat.not_lt_zero _ hk).elim⟩
                   comm := fun _ ↦ rfl }
               naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
      hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
      inv_hom_id := natTrans_ext_val fun _ _ ↦ rfl }
  let eTop : truncImageSimplex X (n + 1) ≅ imageSimplex X :=
    { hom :=
        { app := fun i ↦ { hom := FintypeCat.homMk fun y ↦ ⟨y.1, y.2 i.2⟩, comm := fun _ ↦ rfl }
          naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ Subtype.ext rfl }
      inv := { app := fun _ ↦
                 { hom := FintypeCat.homMk fun y ↦ ⟨y.1, fun _ ↦ y.2⟩, comm := fun _ ↦ rfl }
               naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ Subtype.ext rfl }
      hom_inv_id := natTrans_ext_val fun _ _ ↦ Subtype.ext rfl
      inv_hom_id := natTrans_ext_val fun _ _ ↦ Subtype.ext rfl }
  exact (pi_congr e0.symm).trans ((hstep (n + 1) le_rfl).trans (pi_congr eTop))

/-- Stabilizer $n$-slice $\bar{\mathcal{G}}_f^x = (G_x, G_{f_1(x)}, \dots)$. -/
def stabilizerSlice (X : SimplicialGSet n G) (x₀ : (X.obj 0).V) : Slice n G where
  toFun i := MulAction.stabilizer G ((X.map (homOfLE (Fin.zero_le i))).hom x₀)
  monotone' _ _ h g hg := by
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    rw [← map_comp_hom_apply X (Fin.zero_le _) h, ← action_hom_smul, hg]

@[simp] lemma stabilizerSlice_apply (X : SimplicialGSet n G) (x₀ : (X.obj 0).V)
    (i : Fin (n + 1)) :
    stabilizerSlice X x₀ i =
      MulAction.stabilizer G ((X.map (homOfLE (Fin.zero_le i))).hom x₀) := by rfl

lemma stabilizerSlice_smul (X : SimplicialGSet n G) (g : G) (x₀ : (X.obj 0).V) :
    stabilizerSlice X (g • x₀) = g • stabilizerSlice X x₀ := by
  ext i x
  simp only [stabilizerSlice_apply, smul_slice_apply, MulAction.mem_stabilizer_iff,
    action_hom_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.conj_inv_apply]
  constructor <;> intro h
  · rw [mul_smul, mul_smul, h, inv_smul_smul]
  · calc x • (g • (X.map (homOfLE (Fin.zero_le i))).hom x₀)
        = g • ((g⁻¹ * x * g) • (X.map (homOfLE (Fin.zero_le i))).hom x₀) := by simp [mul_smul]
      _ = g • (X.map (homOfLE (Fin.zero_le i))).hom x₀ := by rw [h]

private lemma zeroSubsetClosed (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) :
    ∀ g : G, ∀ x₀ ∈ { x₀ : (X.obj 0).V | Quotient.mk (MulAction.orbitRel G (X.obj 0).V) x₀ ∈ F },
      g • x₀ ∈ { x₀ : (X.obj 0).V | Quotient.mk (MulAction.orbitRel G (X.obj 0).V) x₀ ∈ F } := by
  intro g x₀ hx₀
  have hrel : Quotient.mk (MulAction.orbitRel G (X.obj 0).V) (g • x₀) =
      Quotient.mk (MulAction.orbitRel G (X.obj 0).V) x₀ :=
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  change Quotient.mk (MulAction.orbitRel G (X.obj 0).V) (g • x₀) ∈ F; rwa [hrel]

private noncomputable def zeroSubsetSimplex (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) : SimplicialGSet n G :=
  pullbackSimplex X 0
    { x₀ : (X.obj 0).V | Quotient.mk (MulAction.orbitRel G (X.obj 0).V) x₀ ∈ F }
    (zeroSubsetClosed X F)

private noncomputable def zeroSubsetEquiv (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) (j : Fin (n + 1)) :
    ((zeroSubsetSimplex X F).obj j).V ≃
      pullbackPred X 0
        { x₀ : (X.obj 0).V | Quotient.mk (MulAction.orbitRel G (X.obj 0).V) x₀ ∈ F } j :=
  pullbackSimplexObjEquiv X 0 _ (zeroSubsetClosed X F) j

private lemma zeroSubsetEquiv_smul (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) (j : Fin (n + 1)) (g : G)
    (x : ((zeroSubsetSimplex X F).obj j).V) :
    (zeroSubsetEquiv X F j (g • x)).1 = g • (zeroSubsetEquiv X F j x).1 :=
  pullbackSimplexObjEquiv_smul X 0 _ (zeroSubsetClosed X F) j g x

private lemma zeroSubsetEquiv_map (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) {j₁ j₂ : Fin (n + 1)}
    (f : j₁ ⟶ j₂) (x : ((zeroSubsetSimplex X F).obj j₁).V) :
    (zeroSubsetEquiv X F j₂ (((zeroSubsetSimplex X F).map f).hom x)).1 =
      (X.map f).hom (zeroSubsetEquiv X F j₁ x).1 :=
  pullbackSimplexObjEquiv_map X 0 _ (zeroSubsetClosed X F) f x

private noncomputable def zeroSubsetIncl (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) :
    zeroSubsetSimplex X F ⟶ X :=
  pullbackSimplexIncl X 0 _ (zeroSubsetClosed X F)

private lemma zeroSubsetIncl_app_hom (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) (j : Fin (n + 1))
    (x : ((zeroSubsetSimplex X F).obj j).V) :
    ((zeroSubsetIncl X F).app j).hom x = (zeroSubsetEquiv X F j x).1 :=
  pullbackSimplexIncl_app_hom X 0 _ (zeroSubsetClosed X F) j x

private noncomputable def zeroSubsetLift {Z : SimplicialGSet n G} (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) (φ : Z ⟶ X)
    (hφ : ∀ z : (Z.obj 0).V,
      Quotient.mk (MulAction.orbitRel G (X.obj 0).V) ((φ.app 0).hom z) ∈ F) :
    Z ⟶ zeroSubsetSimplex X F :=
  pullbackSimplexLift 0 _ (zeroSubsetClosed X F) φ hφ

private lemma zeroSubsetLift_app_hom_val {Z : SimplicialGSet n G} (X : SimplicialGSet n G)
    (F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) (φ : Z ⟶ X)
    (hφ : ∀ z : (Z.obj 0).V,
      Quotient.mk (MulAction.orbitRel G (X.obj 0).V) ((φ.app 0).hom z) ∈ F)
    (j : Fin (n + 1)) (z : (Z.obj j).V) :
    (zeroSubsetEquiv X F j (((zeroSubsetLift X F φ hφ).app j).hom z)).1 = (φ.app j).hom z :=
  pullbackSimplexLift_app_hom_val 0 _ (zeroSubsetClosed X F) φ hφ j z

private noncomputable def zeroSubsetSimplexSubIso (X : SimplicialGSet n G)
    (F G' : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V)) (hGF : G' ⊆ F)
    (S : Set ((zeroSubsetSimplex X F).obj 0).V) (hS : ∀ g : G, ∀ y ∈ S, g • y ∈ S)
    (hiff : ∀ y : ((zeroSubsetSimplex X F).obj 0).V,
      y ∈ S ↔ Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
        (zeroSubsetEquiv X F 0 y).1 ∈ G') :
    pullbackSimplex (zeroSubsetSimplex X F) 0 S hS ≅ zeroSubsetSimplex X G' :=
  let eS := pullbackSimplexObjEquiv (zeroSubsetSimplex X F) 0 S hS
  let φHom : pullbackSimplex (zeroSubsetSimplex X F) 0 S hS ⟶ X :=
    pullbackSimplexIncl _ 0 S hS ≫ zeroSubsetIncl X F
  let φInv : zeroSubsetSimplex X G' ⟶ zeroSubsetSimplex X F :=
    zeroSubsetLift X F (zeroSubsetIncl X G') fun x ↦ by
      rw [zeroSubsetIncl_app_hom]
      have hx := mem_pullbackPred_iff.mp (zeroSubsetEquiv X G' 0 x).2 le_rfl
      rw [map_refl_hom_apply] at hx
      exact hGF hx
  { hom := zeroSubsetLift X G' φHom fun y ↦ by
      change Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
        (((zeroSubsetIncl X F).app 0).hom
          (((pullbackSimplexIncl (zeroSubsetSimplex X F) 0 S hS).app 0).hom y)) ∈ G'
      rw [zeroSubsetIncl_app_hom, pullbackSimplexIncl_app_hom]
      refine (hiff _).mp ?_
      have hy := mem_pullbackPred_iff.mp (eS 0 y).2 le_rfl
      rwa [map_refl_hom_apply] at hy
    inv := pullbackSimplexLift 0 S hS φInv fun x ↦ (hiff _).mpr <| by
      dsimp only [φInv]
      rw [zeroSubsetLift_app_hom_val, zeroSubsetIncl_app_hom]
      have hx := mem_pullbackPred_iff.mp (zeroSubsetEquiv X G' 0 x).2 le_rfl
      rwa [map_refl_hom_apply] at hx
    hom_inv_id := natTrans_ext_val fun k y ↦ (eS k).injective <| Subtype.ext <|
      (zeroSubsetEquiv X F k).injective <| Subtype.ext <| by
        change (zeroSubsetEquiv X F k (eS k (((pullbackSimplexLift 0 S hS φInv _).app k).hom
            (((zeroSubsetLift X G' φHom _).app k).hom y))).1).1 =
          (zeroSubsetEquiv X F k (eS k y).1).1
        rw [pullbackSimplexLift_app_hom_val]
        dsimp only [φInv]
        rw [zeroSubsetLift_app_hom_val, zeroSubsetIncl_app_hom, zeroSubsetLift_app_hom_val]
        change ((zeroSubsetIncl X F).app k).hom
            (((pullbackSimplexIncl _ 0 S hS).app k).hom y) = _
        rw [zeroSubsetIncl_app_hom, pullbackSimplexIncl_app_hom]
    inv_hom_id := natTrans_ext_val fun k x ↦ (zeroSubsetEquiv X G' k).injective <|
      Subtype.ext <| by
        change (zeroSubsetEquiv X G' k (((zeroSubsetLift X G' φHom _).app k).hom
            (((pullbackSimplexLift 0 S hS φInv _).app k).hom x))).1 =
          (zeroSubsetEquiv X G' k x).1
        rw [zeroSubsetLift_app_hom_val]
        change ((zeroSubsetIncl X F).app k).hom (((pullbackSimplexIncl _ 0 S hS).app k).hom
            (((pullbackSimplexLift 0 S hS φInv _).app k).hom x)) =
          (zeroSubsetEquiv X G' k x).1
        rw [zeroSubsetIncl_app_hom, pullbackSimplexIncl_app_hom, pullbackSimplexLift_app_hom_val]
        dsimp only [φInv]
        rw [zeroSubsetLift_app_hom_val, zeroSubsetIncl_app_hom] }

private noncomputable def zeroSubsetOrbitPt (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) : ((zeroSubsetSimplex X {ω}).obj 0).V :=
  (zeroSubsetEquiv X {ω} 0).symm ⟨ω.out, mem_pullbackPred_iff.mpr fun _ ↦ by
    change Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
      ((X.map (homOfLE (le_refl (0 : Fin (n + 1))))).hom ω.out) ∈ ({ω} : Finset _)
    rw [map_refl_hom_apply, Finset.mem_singleton, Quotient.out_eq]⟩

private lemma zeroSubsetOrbitPt_val (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) :
    (zeroSubsetEquiv X {ω} 0 (zeroSubsetOrbitPt X ω)).1 = ω.out :=
  congrArg Subtype.val ((zeroSubsetEquiv X {ω} 0).apply_symm_apply _)

private noncomputable def quotientSimplexToImageOrbitFun (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) (i : Fin (n + 1)) :
    G ⧸ stabilizerSlice X ω.out i → ((imageSimplex (zeroSubsetSimplex X {ω})).obj i).V :=
  Quotient.lift
    (fun g : G ↦ g •
      ⟨((zeroSubsetSimplex X {ω}).map (homOfLE (Fin.zero_le i))).hom (zeroSubsetOrbitPt X ω),
        ⟨zeroSubsetOrbitPt X ω, rfl⟩⟩)
    (fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ stabilizerSlice X ω.out i := (QuotientGroup.leftRel_apply).mp hab
      rw [stabilizerSlice_apply, MulAction.mem_stabilizer_iff] at hmem
      apply Subtype.ext; apply (zeroSubsetEquiv X {ω} i).injective; apply Subtype.ext
      change (zeroSubsetEquiv X {ω} i (a • ((zeroSubsetSimplex X {ω}).map
          (homOfLE (Fin.zero_le i))).hom (zeroSubsetOrbitPt X ω))).1 =
        (zeroSubsetEquiv X {ω} i (b • ((zeroSubsetSimplex X {ω}).map
          (homOfLE (Fin.zero_le i))).hom (zeroSubsetOrbitPt X ω))).1
      rw [zeroSubsetEquiv_smul, zeroSubsetEquiv_smul, zeroSubsetEquiv_map, zeroSubsetOrbitPt_val]
      calc a • (X.map (homOfLE (Fin.zero_le i))).hom ω.out
          = a • ((a⁻¹ * b) • (X.map (homOfLE (Fin.zero_le i))).hom ω.out) := by rw [hmem]
        _ = b • (X.map (homOfLE (Fin.zero_le i))).hom ω.out := by simp [← mul_smul])

private lemma quotientSimplexToImageOrbitFun_mk (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) (i : Fin (n + 1)) (g : G) :
    quotientSimplexToImageOrbitFun X ω i (g : G ⧸ stabilizerSlice X ω.out i) =
      g • ⟨((zeroSubsetSimplex X {ω}).map (homOfLE (Fin.zero_le i))).hom
          (zeroSubsetOrbitPt X ω),
        ⟨zeroSubsetOrbitPt X ω, rfl⟩⟩ := by
  rfl

private lemma quotientSimplexToImageOrbitFun_bijective (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) (i : Fin (n + 1)) :
    Function.Bijective (quotientSimplexToImageOrbitFun X ω i) := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with | h g₁ =>
    induction q₂ using Quotient.inductionOn with | h g₂ =>
    rw [QuotientGroup.eq, stabilizerSlice_apply, MulAction.mem_stabilizer_iff]
    have hval := congrArg (fun z : ((imageSimplex (zeroSubsetSimplex X {ω})).obj i).V ↦
      (zeroSubsetEquiv X {ω} i z.1).1) hq
    change (zeroSubsetEquiv X {ω} i (g₁ • ((zeroSubsetSimplex X {ω}).map
        (homOfLE (Fin.zero_le i))).hom (zeroSubsetOrbitPt X ω))).1 =
      (zeroSubsetEquiv X {ω} i (g₂ • ((zeroSubsetSimplex X {ω}).map
        (homOfLE (Fin.zero_le i))).hom (zeroSubsetOrbitPt X ω))).1 at hval
    rw [zeroSubsetEquiv_smul, zeroSubsetEquiv_smul, zeroSubsetEquiv_map,
      zeroSubsetOrbitPt_val] at hval
    rw [mul_smul, ← hval, inv_smul_smul]
  · rcases y.2 with ⟨y₀, hy₀⟩
    have hy₀mem := mem_pullbackPred_iff.mp (zeroSubsetEquiv X {ω} 0 y₀).2 le_rfl
    change Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
      ((X.map (homOfLE (le_refl (0 : Fin (n + 1))))).hom
        (zeroSubsetEquiv X {ω} 0 y₀).1) ∈ ({ω} : Finset _) at hy₀mem
    rw [map_refl_hom_apply, Finset.mem_singleton] at hy₀mem
    obtain ⟨g, hg⟩ := Quotient.exact (hy₀mem.trans (Quotient.out_eq ω).symm)
    refine ⟨(g : G ⧸ stabilizerSlice X ω.out i),
      Subtype.ext ((zeroSubsetEquiv X {ω} i).injective (Subtype.ext ?_))⟩
    change (zeroSubsetEquiv X {ω} i (g • ((zeroSubsetSimplex X {ω}).map
        (homOfLE (Fin.zero_le i))).hom (zeroSubsetOrbitPt X ω))).1 = (zeroSubsetEquiv X {ω} i y.1).1
    rw [zeroSubsetEquiv_smul, zeroSubsetEquiv_map, zeroSubsetOrbitPt_val,
      ← congrArg (fun z ↦ (zeroSubsetEquiv X {ω} i z).1) hy₀, zeroSubsetEquiv_map,
      ← action_hom_smul]
    exact congrArg (X.map (homOfLE (Fin.zero_le i))).hom hg

private noncomputable def quotientSimplexIsoImageOrbitObj (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) [Finite G] (i : Fin (n + 1)) :
    (quotientSimplex (stabilizerSlice X ω.out)).obj i ≅
      (imageSimplex (zeroSubsetSimplex X {ω})).obj i :=
  let eEquiv := Equiv.ofBijective (quotientSimplexToImageOrbitFun X ω i)
    (quotientSimplexToImageOrbitFun_bijective X ω i)
  have hequiv : ∀ (g : G) (q : G ⧸ stabilizerSlice X ω.out i),
      eEquiv (g • q) = g • eEquiv q := fun g q ↦ Quotient.inductionOn q fun a ↦
    Subtype.ext (mul_smul g a _)
  { hom := { hom := FintypeCat.homMk eEquiv
             comm := fun g ↦ FintypeCat.hom_ext _ _ fun q ↦ hequiv g q }
    inv := { hom := FintypeCat.homMk eEquiv.symm
             comm := fun g ↦ FintypeCat.hom_ext _ _ fun y ↦ eEquiv.injective <| by
               change eEquiv (eEquiv.symm (g • y)) = eEquiv (g • eEquiv.symm y)
               rw [eEquiv.apply_symm_apply, hequiv, eEquiv.apply_symm_apply] }
    hom_inv_id := action_hom_ext fun q ↦ eEquiv.symm_apply_apply q
    inv_hom_id := action_hom_ext fun y ↦ eEquiv.apply_symm_apply y }

private lemma quotientSimplexIsoImageOrbitObj_hom_mk (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) [Finite G] (i : Fin (n + 1)) (g : G) :
    ((quotientSimplexIsoImageOrbitObj X ω i).hom.hom (g : G ⧸ stabilizerSlice X ω.out i)).1 =
      g • ((zeroSubsetSimplex X {ω}).map (homOfLE (Fin.zero_le i))).hom
        (zeroSubsetOrbitPt X ω) := by
  rfl

private noncomputable def quotientSimplexIsoImageOrbit (X : SimplicialGSet n G)
    (ω : MulAction.orbitRel.Quotient G (X.obj 0).V) [Finite G] :
    quotientSimplex (stabilizerSlice X ω.out) ≅
      imageSimplex (zeroSubsetSimplex X {ω}) := by
  refine SimplicialGSet.isoMk (quotientSimplexIsoImageOrbitObj X ω) fun i ↦ ?_
  rw [stepMap_def, stepMap_def]
  refine action_hom_ext fun q ↦ Quotient.inductionOn q fun g ↦
    Subtype.ext ((zeroSubsetEquiv X {ω} i.succ).injective (Subtype.ext ?_))
  have hGoal : (zeroSubsetEquiv X {ω} i.succ (g • ((zeroSubsetSimplex X {ω}).map
        (homOfLE (Fin.zero_le i.succ))).hom (zeroSubsetOrbitPt X ω))).1 =
      (zeroSubsetEquiv X {ω} i.succ (((zeroSubsetSimplex X {ω}).map
        (homOfLE i.castSucc_le_succ)).hom
          (g • ((zeroSubsetSimplex X {ω}).map
            (homOfLE (Fin.zero_le i.castSucc))).hom (zeroSubsetOrbitPt X ω)))).1 := by
    rw [zeroSubsetEquiv_smul, zeroSubsetEquiv_map, zeroSubsetEquiv_map, zeroSubsetEquiv_smul,
      zeroSubsetEquiv_map, zeroSubsetOrbitPt_val, action_hom_smul, map_comp_hom_apply]
  exact hGoal

/-- Lemma 2.15: Every $(n, G)$-simplex $X$ decomposes in $B_n(G)$ over $G$-orbits of $X_0$
as $\pi(X) = \sum_{\omega \in G \backslash X_0} \langle \bar{\mathcal{G}}_f^{\omega.\mathrm{out}}
\rangle_G$. -/
theorem pi_eq_sum_stabilizerSlice [Finite G] (X : SimplicialGSet n G) :
    pi X = ∑ ω : MulAction.orbitRel.Quotient G (X.obj 0).V,
      sliceGen (stabilizerSlice X ω.out) := by
  classical
  have hsum : ∀ F : Finset (MulAction.orbitRel.Quotient G (X.obj 0).V),
      pi (zeroSubsetSimplex X F) = ∑ ω ∈ F, pi (zeroSubsetSimplex X {ω}) := by
    intro F; induction F using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact pi_eq_zero_of_isEmpty_zero _ ⟨fun x ↦ by
        have hx := mem_pullbackPred_iff.mp (zeroSubsetEquiv X ∅ 0 x).2 le_rfl
        rw [map_refl_hom_apply] at hx; exact Finset.notMem_empty _ hx⟩
    | insert ω F hω ih =>
      rw [Finset.sum_insert hω, ← ih]
      let Y := zeroSubsetSimplex X (insert ω F)
      let S₁ : Set (Y.obj 0).V :=
        { y | Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
          (zeroSubsetEquiv X (insert ω F) 0 y).1 = ω }
      let S₂ : Set (Y.obj 0).V :=
        { y | Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
          (zeroSubsetEquiv X (insert ω F) 0 y).1 ∈ F }
      have hS₁ : ∀ g : G, ∀ y ∈ S₁, g • y ∈ S₁ := fun g y hy ↦ by
        have hrel : Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
              (zeroSubsetEquiv X (insert ω F) 0 (g • y)).1 =
            Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
              (zeroSubsetEquiv X (insert ω F) 0 y).1 := by
          rw [zeroSubsetEquiv_smul]
          exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
        exact hrel.trans hy
      have hS₂ : ∀ g : G, ∀ y ∈ S₂, g • y ∈ S₂ := fun g y hy ↦ by
        have hrel : Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
              (zeroSubsetEquiv X (insert ω F) 0 (g • y)).1 =
            Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
              (zeroSubsetEquiv X (insert ω F) 0 y).1 := by
          rw [zeroSubsetEquiv_smul]
          exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
        change Quotient.mk (MulAction.orbitRel G (X.obj 0).V)
          (zeroSubsetEquiv X (insert ω F) 0 (g • y)).1 ∈ F
        rwa [hrel]
      have hc : IsCompl S₁ S₂ := by
        refine ⟨Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ hω (h1 ▸ h2), ?_⟩
        rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
        intro y; have hy := mem_pullbackPred_iff.mp (zeroSubsetEquiv X (insert ω F) 0 y).2 le_rfl
        rw [map_refl_hom_apply] at hy; exact Finset.mem_insert.mp hy
      have e₁ := zeroSubsetSimplexSubIso X (insert ω F) {ω}
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) S₁ hS₁
        (fun _ ↦ Finset.mem_singleton.symm)
      have e₂ := zeroSubsetSimplexSubIso X (insert ω F) F
        (Finset.subset_insert _ _) S₂ hS₂ (fun _ ↦ Iff.rfl)
      exact pi_eq_add_of_isDecompTriple (isDecompTriple_iff.mpr ⟨0, S₁, S₂,
        isDecompAt_iff.mpr ⟨hS₁, hS₂, hc, ⟨e₁.symm⟩, ⟨e₂.symm⟩⟩⟩)
  have eUniv : zeroSubsetSimplex X Finset.univ ≅ X :=
    { hom := zeroSubsetIncl X Finset.univ
      inv := zeroSubsetLift X Finset.univ (𝟙 X) fun _ ↦ Finset.mem_univ _
      hom_inv_id := natTrans_ext_val fun j x ↦
        (zeroSubsetEquiv X Finset.univ j).injective <| Subtype.ext <| by
          change (zeroSubsetEquiv X Finset.univ j
              (((zeroSubsetLift X Finset.univ (𝟙 X) _).app j).hom
                (((zeroSubsetIncl X Finset.univ).app j).hom x))).1 =
            (zeroSubsetEquiv X Finset.univ j x).1
          rw [zeroSubsetLift_app_hom_val, zeroSubsetIncl_app_hom]; rfl
      inv_hom_id := pullbackSimplexLift_comp_incl 0 _ (zeroSubsetClosed X Finset.univ) (𝟙 X) _ }
  rw [← pi_congr eUniv, hsum Finset.univ]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [pi_eq_pi_imageSimplex, sliceGen_def]
  exact pi_congr (quotientSimplexIsoImageOrbit X ω).symm

/-- Corollary 2.16: The orbit slice generators $\langle o \rangle_G$ generate $B_n(G)$. -/
theorem closure_range_sliceOrbitGen_eq_top [Finite G] :
    AddSubgroup.closure (Set.range (sliceOrbitGen (n := n) (G := G))) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']; intro x
  induction x using SimplicialBurnside.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | pi_mem X =>
    rw [pi_eq_sum_stabilizerSlice X]
    exact AddSubgroup.sum_mem _ fun ω _ ↦
      AddSubgroup.subset_closure ⟨SliceOrbit.mk (stabilizerSlice X ω.out), sliceOrbitGen_mk _⟩
  | neg _ ha => exact AddSubgroup.neg_mem _ ha
  | add _ _ ha hb => exact AddSubgroup.add_mem _ ha hb

/-- Corollary 2.16: every element of $B_n(G)$ is a finite $\mathbb{Z}$-linear combination of
orbit slice generators $\langle o \rangle_G$. -/
theorem exists_sum_sliceOrbitGen [Finite G] (x : SimplicialBurnside n G) :
    ∃ c : SliceOrbit n G → ℤ, x = ∑ o : SliceOrbit n G, c o • sliceOrbitGen o := by
  classical
  let H : AddSubgroup (SimplicialBurnside n G) :=
    { carrier := { y | ∃ c : SliceOrbit n G → ℤ, y = ∑ o : SliceOrbit n G, c o • sliceOrbitGen o }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]⟩ }
  have hclosure : AddSubgroup.closure (Set.range (sliceOrbitGen (n := n) (G := G))) ≤ H :=
    (AddSubgroup.closure_le _).mpr <| by
      rintro _ ⟨o₀, rfl⟩; exact ⟨fun o ↦ if o = o₀ then 1 else 0, by simp [ite_smul]⟩
  rw [closure_range_sliceOrbitGen_eq_top] at hclosure; exact hclosure (Set.mem_univ x)

end OrbitDecomposition

/-! ### Remark 2.12: Canonical identification $B_0(G) \simeq_+ A(G)$ -/

section ZeroBurnsideEquiv

variable {G : Type u} [Group G]

private def orbitEquivOfEquivariant {α β : Type*} [MulAction G α] [MulAction G β]
    (e : α ≃ β) (he : ∀ (g : G) (a : α), e (g • a) = g • e a) :
    MulAction.orbitRel.Quotient G α ≃ MulAction.orbitRel.Quotient G β where
  toFun := Quotient.lift (fun a ↦ Quotient.mk (MulAction.orbitRel G β) (e a)) fun _ a₂ h ↦
    let ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, hg ▸ (he g a₂).symm⟩)
  invFun := Quotient.lift (fun b ↦ Quotient.mk (MulAction.orbitRel G α) (e.symm b)) fun _ _ h ↦
    let ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, e.injective (by rw [he, e.apply_symm_apply, hg,
      e.apply_symm_apply])⟩)
  left_inv q := Quotient.inductionOn q fun _ ↦ by simp
  right_inv q := Quotient.inductionOn q fun _ ↦ by simp

private lemma orbitTypeOfOrbit_equiv {α β : Type*} [MulAction G α] [MulAction G β]
    (e : α ≃ β) (he : ∀ (g : G) (a : α), e (g • a) = g • e a)
    (q : MulAction.orbitRel.Quotient G α) :
    MulAction.orbitTypeOfOrbit (orbitEquivOfEquivariant e he q) = MulAction.orbitTypeOfOrbit q := by
  induction q using Quotient.inductionOn with | _ a =>
  change MulAction.orbitTypeOfOrbit (Quotient.mk (MulAction.orbitRel G β) (e a)) =
    MulAction.orbitTypeOfOrbit (Quotient.mk (MulAction.orbitRel G α) a)
  rw [MulAction.orbitTypeOfOrbit_mk, MulAction.orbitTypeOfOrbit_mk]
  congr 1; ext g; simp only [MulAction.mem_stabilizer_iff]; rw [← he]; exact e.injective.eq_iff

private def orbitSumEquiv {α β : Type*} [MulAction G α] [MulAction G β] :
    MulAction.orbitRel.Quotient G (α ⊕ β) ≃
      MulAction.orbitRel.Quotient G α ⊕ MulAction.orbitRel.Quotient G β where
  toFun := Quotient.lift
    (Sum.elim (fun a ↦ Sum.inl (Quotient.mk (MulAction.orbitRel G α) a))
      (fun b ↦ Sum.inr (Quotient.mk (MulAction.orbitRel G β) b)))
    (by
      rintro (a₁ | b₁) (a₂ | b₂) h <;> rcases MulAction.mem_orbit_iff.mp h with ⟨g, hg⟩
      · exact congrArg Sum.inl
          (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, by simpa using hg⟩))
      · have hf : Sum.inr (g • b₂) = (Sum.inl a₁ : α ⊕ β) := hg; cases hf
      · have hf : Sum.inl (g • a₂) = (Sum.inr b₁ : α ⊕ β) := hg; cases hf
      · exact congrArg Sum.inr
          (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, by simpa using hg⟩)))
  invFun := Sum.elim
    (Quotient.lift (fun a ↦ Quotient.mk (MulAction.orbitRel G (α ⊕ β)) (Sum.inl a))
      fun _ _ h ↦ let ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
        Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, by simp [hg]⟩))
    (Quotient.lift (fun b ↦ Quotient.mk (MulAction.orbitRel G (α ⊕ β)) (Sum.inr b))
      fun _ _ h ↦ let ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
        Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, by simp [hg]⟩))
  left_inv q := Quotient.inductionOn q <| by rintro (a | b) <;> rfl
  right_inv := by rintro (q | q) <;> induction q using Quotient.inductionOn <;> rfl

private lemma orbitTypeOfOrbit_sum {α β : Type*} [MulAction G α] [MulAction G β]
    [Finite α] [Finite β] :
    (∑ q : MulAction.orbitRel.Quotient G (α ⊕ β),
        BurnsideRing.basis (MulAction.orbitTypeOfOrbit q)) =
      (∑ q : MulAction.orbitRel.Quotient G α,
          BurnsideRing.basis (MulAction.orbitTypeOfOrbit q)) +
        (∑ q : MulAction.orbitRel.Quotient G β,
          BurnsideRing.basis (MulAction.orbitTypeOfOrbit q)) := by
  rw [Fintype.sum_equiv (orbitSumEquiv (G := G)) _
    (Sum.elim (fun q ↦ BurnsideRing.basis (MulAction.orbitTypeOfOrbit q))
      (fun q ↦ BurnsideRing.basis (MulAction.orbitTypeOfOrbit q)))
    (fun q ↦ by
      induction q using Quotient.inductionOn with | _ x =>
      rcases x with a | b
      · change BurnsideRing.basis (MulAction.orbitTypeOfOrbit
          (Quotient.mk (MulAction.orbitRel G (α ⊕ β)) (Sum.inl a))) =
          BurnsideRing.basis (MulAction.orbitTypeOfOrbit (Quotient.mk (MulAction.orbitRel G α) a))
        rw [MulAction.orbitTypeOfOrbit_mk, MulAction.orbitTypeOfOrbit_mk]
        congr 2; ext g; simp [MulAction.mem_stabilizer_iff]
      · change BurnsideRing.basis (MulAction.orbitTypeOfOrbit
          (Quotient.mk (MulAction.orbitRel G (α ⊕ β)) (Sum.inr b))) =
          BurnsideRing.basis (MulAction.orbitTypeOfOrbit (Quotient.mk (MulAction.orbitRel G β) b))
        rw [MulAction.orbitTypeOfOrbit_mk, MulAction.orbitTypeOfOrbit_mk]
        congr 2; ext g; simp [MulAction.mem_stabilizer_iff]),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

private noncomputable def zeroOrbitBurnside (X : SimplicialGSet 0 G) : BurnsideRing G :=
  ∑ ω : MulAction.orbitRel.Quotient G (X.obj 0).V,
    BurnsideRing.basis (MulAction.orbitTypeOfOrbit ω)

private lemma zeroOrbitBurnside_iso {X Y : SimplicialGSet 0 G} (h : Nonempty (X ≅ Y)) :
    zeroOrbitBurnside X = zeroOrbitBurnside Y := by
  rcases h with ⟨e⟩
  let e₀ : (X.obj 0).V ≃ (Y.obj 0).V :=
    { toFun := (e.hom.app 0).hom, invFun := (e.inv.app 0).hom
      left_inv := fun x ↦
        ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.hom_inv_id_app 0)) x
      right_inv := fun y ↦
        ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.inv_hom_id_app 0)) y }
  refine Fintype.sum_equiv (orbitEquivOfEquivariant e₀ fun g x ↦ action_hom_smul (e.hom.app 0) g x)
    _ _ fun q ↦ ?_
  rw [orbitTypeOfOrbit_equiv]

private lemma zeroOrbitBurnside_decomp {X A B : SimplicialGSet 0 G} (h : IsDecompTriple X A B) :
    zeroOrbitBurnside X = zeroOrbitBurnside A + zeroOrbitBurnside B := by
  classical
  rcases isDecompTriple_iff.mp h with ⟨i, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  obtain rfl := Fin.eq_zero i
  rw [zeroOrbitBurnside_iso ⟨eA⟩, zeroOrbitBurnside_iso ⟨eB⟩]
  let PA := pullbackSimplex X 0 S hS; let PB := pullbackSimplex X 0 T hT
  let ePA := pullbackSimplexObjEquiv X 0 S hS 0
  let ePB := pullbackSimplexObjEquiv X 0 T hT 0
  have hu : S ∪ T = Set.univ := by rw [hc.codisjoint.eq_top, Set.top_eq_univ]
  let eSum : (PA.obj 0).V ⊕ (PB.obj 0).V ≃ (X.obj 0).V :=
    { toFun := Sum.elim (fun a ↦ (ePA a).1) (fun b ↦ (ePB b).1)
      invFun := fun x ↦
        if hxS : x ∈ S then Sum.inl (ePA.symm ⟨x, (pullbackPred_self X 0 S).symm ▸ hxS⟩)
        else Sum.inr (ePB.symm ⟨x, (pullbackPred_self X 0 T).symm ▸
          (by rw [hu]; exact Set.mem_univ x : x ∈ S ∪ T).resolve_left hxS⟩)
      left_inv := by
        rintro (a | b) <;> dsimp
        · have haS : (ePA a).1 ∈ S := by simpa [pullbackPred_self] using (ePA a).2
          split_ifs with h'
          · exact congrArg Sum.inl (ePA.injective (Subtype.ext (congrArg Subtype.val
              (ePA.apply_symm_apply _))))
          · exact (h' haS).elim
        · have hbT : (ePB b).1 ∈ T := by simpa [pullbackPred_self] using (ePB b).2
          have hbS : (ePB b).1 ∉ S := fun hSmem ↦ Set.disjoint_iff.mp hc.disjoint ⟨hSmem, hbT⟩
          split_ifs with h'
          · exact (hbS h').elim
          · exact congrArg Sum.inr (ePB.injective (Subtype.ext (congrArg Subtype.val
              (ePB.apply_symm_apply _))))
      right_inv := fun x ↦ by
        dsimp; split_ifs
        · exact congrArg Subtype.val (ePA.apply_symm_apply _)
        · exact congrArg Subtype.val (ePB.apply_symm_apply _) }
  have heSum : ∀ (g : G) (z : (PA.obj 0).V ⊕ (PB.obj 0).V), eSum (g • z) = g • eSum z := by
    rintro g (a | b)
    · exact pullbackSimplexObjEquiv_smul X 0 S hS 0 g a
    · exact pullbackSimplexObjEquiv_smul X 0 T hT 0 g b
  have heq : zeroOrbitBurnside X =
      ∑ q : MulAction.orbitRel.Quotient G ((PA.obj 0).V ⊕ (PB.obj 0).V),
        BurnsideRing.basis (MulAction.orbitTypeOfOrbit q) := by
    symm
    refine Fintype.sum_equiv (orbitEquivOfEquivariant eSum heSum) _ _ fun q ↦ ?_
    rw [orbitTypeOfOrbit_equiv]
  rw [heq, orbitTypeOfOrbit_sum]; rfl

private lemma orbitType_exists_rep (o : OrbitType G) :
    ∃ H : Subgroup G, OrbitType.mk H = o := OrbitType.ind (fun H ↦ ⟨H, rfl⟩) o

private noncomputable def orbitRep (o : OrbitType G) : Subgroup G :=
  Classical.choose (orbitType_exists_rep o)

private lemma orbitType_mk_orbitRep (o : OrbitType G) : OrbitType.mk (orbitRep o) = o :=
  Classical.choose_spec (orbitType_exists_rep o)

private noncomputable def zeroToBurnsideHom : SimplicialBurnside 0 G →+ BurnsideRing G :=
  liftAddMonoidHom zeroOrbitBurnside zeroOrbitBurnside_iso zeroOrbitBurnside_decomp

private lemma zeroToBurnsideHom_pi (X : SimplicialGSet 0 G) :
    zeroToBurnsideHom (pi X) = zeroOrbitBurnside X :=
  liftAddMonoidHom_pi zeroOrbitBurnside zeroOrbitBurnside_iso zeroOrbitBurnside_decomp X

private noncomputable def burnsideToZeroHom [Finite G] :
    BurnsideRing G →+ SimplicialBurnside 0 G where
  toFun b := b.toFinsupp.sum fun o c ↦ c • sliceGen (OrderHom.const (Fin 1) (orbitRep o))
  map_zero' := by simp [BurnsideRing.toFinsupp_zero]
  map_add' x y := by
    rw [BurnsideRing.toFinsupp_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma burnsideToZeroHom_basis [Finite G] (H : Subgroup G) :
    burnsideToZeroHom (BurnsideRing.basis (OrbitType.mk H)) =
      sliceGen (OrderHom.const (Fin 1) H) := by
  change (BurnsideRing.basis (OrbitType.mk H)).toFinsupp.sum
    (fun o c ↦ c • sliceGen (OrderHom.const (Fin 1) (orbitRep o))) = _
  rw [BurnsideRing.toFinsupp_basis, Finsupp.sum_single_index (by simp), one_smul]
  refine sliceGen_eq_of_isConjSlice ?_
  have hconj : Subgroup.IsConjugate (orbitRep (OrbitType.mk H)) H := by
    rw [← OrbitType.mk_eq_mk_iff, orbitType_mk_orbitRep]
  rcases Subgroup.isConjugate_iff.mp hconj with ⟨g, hg⟩
  exact isConjSlice_iff.mpr ⟨g, DFunLike.ext _ _ fun _ ↦ hg⟩

/-- Remark 2.12: Canonical additive group isomorphism $B_0(G) \simeq_+ A(G)$. -/
noncomputable def simplicialBurnsideZeroAddEquiv [Finite G] :
    SimplicialBurnside 0 G ≃+ BurnsideRing G where
  toFun := zeroToBurnsideHom
  invFun := burnsideToZeroHom
  map_add' := zeroToBurnsideHom.map_add
  left_inv x := by
    suffices (burnsideToZeroHom.comp zeroToBurnsideHom) =
        AddMonoidHom.id (SimplicialBurnside 0 G) from
      congrArg (fun f : SimplicialBurnside 0 G →+ SimplicialBurnside 0 G ↦ f x) this
    refine ext_pi fun X ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    rw [zeroToBurnsideHom_pi, zeroOrbitBurnside, map_sum, pi_eq_sum_stabilizerSlice X]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hmk : MulAction.orbitTypeOfOrbit ω = OrbitType.mk (MulAction.stabilizer G ω.out) := by
      conv_lhs => rw [← Quotient.out_eq ω]
      exact MulAction.orbitTypeOfOrbit_mk _
    rw [hmk, burnsideToZeroHom_basis]
    refine congrArg sliceGen (DFunLike.ext _ _ fun i ↦ ?_)
    obtain rfl := Fin.eq_zero i
    simp [stabilizerSlice_apply]
  right_inv b := by
    rw [← BurnsideRing.sum_coeff_smul_basis b, map_sum, map_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [map_zsmul, map_zsmul]; congr 1
    induction o using OrbitType.ind with | _ H =>
    rw [burnsideToZeroHom_basis, sliceGen_def, zeroToBurnsideHom_pi, zeroOrbitBurnside]
    let q₀ : MulAction.orbitRel.Quotient G
        ((quotientSimplex (OrderHom.const (Fin 1) H)).obj 0).V :=
      Quotient.mk _ ((1 : G) : G ⧸ H)
    have huniq : ∀ q : MulAction.orbitRel.Quotient G
        ((quotientSimplex (OrderHom.const (Fin 1) H)).obj 0).V, q = q₀ := fun q ↦ by
      induction q using Quotient.inductionOn with | _ x =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, by
        change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H); rw [mul_one]⟩))
    rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ (hne (huniq q)).elim)
      (fun h ↦ (h (Finset.mem_univ q₀)).elim)]
    change BurnsideRing.basis (MulAction.orbitTypeOfOrbit
      (Quotient.mk (MulAction.orbitRel G _) ((1 : G) : G ⧸ H))) = BurnsideRing.basis _
    rw [MulAction.orbitTypeOfOrbit_mk]
    congr 2; ext g; rw [MulAction.mem_stabilizer_iff]
    change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]

@[simp] lemma simplicialBurnsideZeroAddEquiv_pi [Finite G] (X : SimplicialGSet 0 G) :
    simplicialBurnsideZeroAddEquiv (pi X) =
      ∑ ω : MulAction.orbitRel.Quotient G (X.obj 0).V,
        BurnsideRing.basis (MulAction.orbitTypeOfOrbit ω) := by
  change zeroToBurnsideHom (pi X) = _
  rw [zeroToBurnsideHom_pi]; rfl

@[simp] lemma simplicialBurnsideZeroAddEquiv_symm_basis_mk [Finite G] (H : Subgroup G) :
    simplicialBurnsideZeroAddEquiv.symm (BurnsideRing.basis (OrbitType.mk H)) =
      sliceGen (OrderHom.const (Fin 1) H) :=
  burnsideToZeroHom_basis H

@[simp] lemma simplicialBurnsideZeroAddEquiv_sliceGen [Finite G] (S : Slice 0 G) :
    simplicialBurnsideZeroAddEquiv (sliceGen S) = BurnsideRing.basis (OrbitType.mk (S 0)) := by
  have heq : S = OrderHom.const (Fin 1) (S 0) :=
    DFunLike.ext _ _ fun i ↦ by obtain rfl := Fin.eq_zero i; rfl
  rw [heq]
  have heq0 : ((OrderHom.const (Fin 1) (S 0)) 0) = S 0 := rfl
  rw [heq0, ← simplicialBurnsideZeroAddEquiv_symm_basis_mk (S 0), AddEquiv.apply_symm_apply]

end ZeroBurnsideEquiv

end Papers.arxiv_2109_12620
