module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2109_12620.PrimeIdeals

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Topology.Connected.Clopen

/-!
# Source Discrepancy Counterexamples and Intended-Domain Witnesses

This module formalizes concrete disproofs and counterexamples for the three source discrepancies in
Ibrahima Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`), together with intended-domain
non-vacuity witnesses on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ and
$A_5 = \mathrm{alternatingGroup}(\mathrm{Fin}\, 5)$, under standard Lean axioms.

## Main declarations

In `Papers.arxiv_2109_12620`:
- Unamended empty-summand quotient (Def. 2.8 / Def. 2.11):
  `properPi_emptySimplex_ne_zero`, `properPi_emptySimplex_notMem_closure_quotientSimplex`,
  `not_injective_properToSimplicialBurnside`, `properSimplicialBurnside_empty_disproof_perm_fin3`.
- Non-descent of $d_0$ and monotone maps with $f(0) \neq 0$ (Prop. 2.13, Remark 2.18):
  `twoPtConstSimplexN`, `twoPtConstSimplex`, `isProperDecompTriple_twoPtConstSimplexN`,
  `isProperDecompTriple_twoPtConstSimplex`, `not_exists_precomp_descent_of_zero_ne`,
  `not_exists_faceZero_descent`, `not_exists_properFaceZero_descent`,
  `faceZero_precomp_disproof_perm_fin3`.
- Counterexample to the reverse implication of Prop. 5.6 at $n = 1$ on $G = (A_5 \times A_5) \rtimes
  C_2$: `wreathA5C2`, `wreathBot`, `wreathMid`, `wreathSliceTop`, `wreathSliceMid`,
  `sliceDerivedResidual_wreathSliceTop_eq_mid`, `normalizer_wreathBot`,
  `exists_idempotent_separating_wreathSlices`, `prop5_6_reverse_counterexample`,
  `not_prop5_6_reverse_one_zero`, `not_prop5_6_reverse_universal`.
- Domain witnesses on $S_3$ and $A_5$: `simplicialBurnside_perm_fin3_witness`,
  `not_isSolvable_alternatingGroup_five`, `alternatingGroup_five_witness`,
  `not_isSolvable_wreathA5C2`.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`):
  - Def. 2.8 & Def. 2.11 (L448–450, L475–481): empty-summand disproofs in
    `ProperSimplicialBurnside`.
  - Prop. 2.13 `` (L499–502) & Remark 2.18 (L589–602): $d_0$ and $f(0) \neq 0$
    non-descent disproofs.
  - Prop. 5.6 (L959–965): counterexample on $(A_5 \times A_5) \rtimes C_2$ at $n = 1$.
  - Intended-domain checks for §2–5 on $S_3$ and $A_5$.

## Formalization Notes

- Refutes the unamended non-empty-summand restriction in Def. 2.8 / Def. 2.11 (`L448–450,
  475–481`), the inclusion of $d_0$ in Prop. 2.13 (`L499–502`) and arbitrary monotone maps with
  $f(0) \neq 0$ in Remark 2.18 (`L589–602`), and the unguarded reverse implication of Prop. 5.6 at
  $n \ge 1$ (`L959–965`).
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory
open scoped Pointwise Papers.arxiv_2109_12620

universe u

section SharedHelpers

private lemma action_hom_ext {G : Type u} [Group G] {A B : Action FintypeCat.{u} G}
    {f g : A ⟶ B} (h : ∀ x : A.V, f.hom x = g.hom x) : f = g :=
  Action.hom_ext _ _ (FintypeCat.hom_ext _ _ h)

private lemma natTrans_ext_val {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    {α β : X ⟶ Y}
    (h : ∀ (i : Fin (n + 1)) (x : (X.obj i).V), (α.app i).hom x = (β.app i).hom x) : α = β :=
  NatTrans.ext (funext fun i ↦ action_hom_ext (h i))

private lemma map_refl_hom_apply {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G)
    {i : Fin (n + 1)} (h : i ≤ i) (x : (X.obj i).V) : (X.map (homOfLE h)).hom x = x := by
  have hid : homOfLE h = 𝟙 i := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id]; rfl

private lemma isEmpty_of_iso {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    (e : X ≅ Y) (i : Fin (n + 1)) : IsEmpty (X.obj i).V ↔ IsEmpty (Y.obj i).V :=
  ⟨fun _ ↦ Function.isEmpty (e.inv.app i).hom, fun _ ↦ Function.isEmpty (e.hom.app i).hom⟩

end SharedHelpers

/-! ### Counterexample 1: Unamended empty-summand exclusion (Def. 2.8 / Def. 2.11) -/

section EmptySummandDisproof

private noncomputable def emptyLevelZeroIndicator (n : ℕ) (G : Type u) [Group G]
    (X : SimplicialGSet n G) : ℤ := by
  classical
  exact if ∀ i : Fin (n + 1), IsEmpty (X.obj i).V then 1 else 0

private lemma emptyLevelZeroIndicator_iso {n : ℕ} {G : Type u} [Group G]
    {X Y : SimplicialGSet n G} (h : Nonempty (X ≅ Y)) :
    emptyLevelZeroIndicator n G X = emptyLevelZeroIndicator n G Y := by
  classical
  rcases h with ⟨e⟩
  simp only [emptyLevelZeroIndicator]
  congr 1
  exact propext (forall_congr' fun i ↦ isEmpty_of_iso e i)

private lemma emptyLevelZeroIndicator_properDecomp {n : ℕ} {G : Type u} [Group G]
    {X A B : SimplicialGSet n G} (h : IsProperDecompTriple X A B) :
    emptyLevelZeroIndicator n G X =
      emptyLevelZeroIndicator n G A + emptyLevelZeroIndicator n G B := by
  classical
  obtain ⟨i, ⟨x⟩, ⟨a⟩, ⟨b⟩⟩ := h.nonempty_at
  have hX : ¬ ∀ j : Fin (n + 1), IsEmpty (X.obj j).V := fun hall ↦ (hall i).false x
  have hA : ¬ ∀ j : Fin (n + 1), IsEmpty (A.obj j).V := fun hall ↦ (hall i).false a
  have hB : ¬ ∀ j : Fin (n + 1), IsEmpty (B.obj j).V := fun hall ↦ (hall i).false b
  simp [emptyLevelZeroIndicator, hX, hA, hB]

private noncomputable def properEmptyIndicatorHom (n : ℕ) (G : Type u) [Group G] :
    ProperSimplicialBurnside n G →+ ℤ :=
  properLiftAddMonoidHom (emptyLevelZeroIndicator n G)
    (fun h ↦ emptyLevelZeroIndicator_iso h)
    (fun h ↦ emptyLevelZeroIndicator_properDecomp h)

/-- In the unamended quotient excluding empty decomposition summands, the class of the empty
simplex $\emptyset_n$ is nonzero. -/
theorem properPi_emptySimplex_ne_zero (n : ℕ) (G : Type u) [Group G] :
    properPi (emptySimplex n G) ≠ 0 := by
  intro h0
  have heval := congrArg (properEmptyIndicatorHom n G) h0
  rw [properEmptyIndicatorHom, properLiftAddMonoidHom_properPi, map_zero] at heval
  have hempty : ∀ i : Fin (n + 1), IsEmpty ((emptySimplex n G).obj i).V :=
    fun i ↦ ⟨fun x ↦ PEmpty.elim (by simpa [emptySimplex_obj_V] using x)⟩
  simp [emptyLevelZeroIndicator, hempty] at heval

/-- In the unamended proper quotient, the class of $\emptyset_n$ does not lie in the subgroup
generated by the indecomposable quotient simplices $(G / \bar{\mathcal{S}})_n$. -/
theorem properPi_emptySimplex_notMem_closure_quotientSimplex (n : ℕ) (G : Type u) [Group G]
    [Finite G] :
    properPi (emptySimplex n G) ∉
      AddSubgroup.closure (Set.range fun S : Slice n G ↦ properPi (quotientSimplex S)) := by
  intro hmem
  have hker :
      AddSubgroup.closure (Set.range fun S : Slice n G ↦ properPi (quotientSimplex S)) ≤
        (properEmptyIndicatorHom n G).ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨S, rfl⟩
    change properEmptyIndicatorHom n G (properPi (quotientSimplex S)) = 0
    rw [properEmptyIndicatorHom, properLiftAddMonoidHom_properPi]
    have hne : ¬ ∀ i : Fin (n + 1), IsEmpty ((quotientSimplex S).obj i).V := fun hall ↦
      (hall 0).false ((1 : G) : G ⧸ S 0)
    simp [emptyLevelZeroIndicator, hne]
  have heval : properEmptyIndicatorHom n G (properPi (emptySimplex n G)) = 0 :=
    AddMonoidHom.mem_ker.mp (hker hmem)
  rw [properEmptyIndicatorHom, properLiftAddMonoidHom_properPi] at heval
  have hempty : ∀ i : Fin (n + 1), IsEmpty ((emptySimplex n G).obj i).V :=
    fun i ↦ ⟨fun x ↦ PEmpty.elim (by simpa [emptySimplex_obj_V] using x)⟩
  simp [emptyLevelZeroIndicator, hempty] at heval

/-- The canonical quotient homomorphism from the unamended proper-decomposition Burnside group to
$B_n(G)$ is never injective. -/
theorem not_injective_properToSimplicialBurnside (n : ℕ) (G : Type u) [Group G] :
    ¬ Function.Injective (properToSimplicialBurnside (n := n) (G := G)) := by
  intro hinj
  have hzero :
      properToSimplicialBurnside (properPi (emptySimplex n G)) =
        properToSimplicialBurnside (0 : ProperSimplicialBurnside n G) := by
    rw [properToSimplicialBurnside_properPi, pi_emptySimplex, map_zero]
  exact properPi_emptySimplex_ne_zero n G (hinj hzero)

/-- Concrete refutation on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ of the unamended empty-summand
exclusion in the definition of the simplicial Burnside group. -/
theorem properSimplicialBurnside_empty_disproof_perm_fin3 (n : ℕ) :
    properPi (emptySimplex n (Equiv.Perm (Fin 3))) ≠ 0 ∧
      properToSimplicialBurnside (properPi (emptySimplex n (Equiv.Perm (Fin 3)))) = 0 ∧
      ¬ Function.Injective (properToSimplicialBurnside (n := n) (G := Equiv.Perm (Fin 3))) :=
  ⟨properPi_emptySimplex_ne_zero n (Equiv.Perm (Fin 3)),
    by rw [properToSimplicialBurnside_properPi, pi_emptySimplex],
    not_injective_properToSimplicialBurnside n (Equiv.Perm (Fin 3))⟩

end EmptySummandDisproof

/-! ### Counterexample 2: Non-descent of $d_0$ and monotone $f$ with $f(0) \neq 0$ -/

section FaceZeroAndPrecompDisproof

/-- Explicit $(n + 1, G)$-simplex with two trivial-action points at vertex $0$ (`ULift Bool`) and
one trivial-action point at every vertex $i \ge 1$ (`PUnit`). -/
@[expose]
def twoPtConstSimplexN (n : ℕ) (G : Type u) [Group G] : SimplicialGSet (n + 1) G where
  obj i := match i with
    | ⟨0, _⟩ => { V := FintypeCat.of (ULift.{u} Bool), ρ := 1 }
    | ⟨_ + 1, _⟩ => { V := FintypeCat.of PUnit.{u + 1}, ρ := 1 }
  map {i j} f :=
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 _
    | ⟨0, _⟩, ⟨_ + 1, _⟩ =>
      { hom := FintypeCat.homMk (fun _ ↦ PUnit.unit)
        comm := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
    | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => 𝟙 _
    | ⟨_ + 1, _⟩, ⟨0, _⟩ =>
      False.elim (Nat.not_succ_le_zero _ (Fin.le_def.mp (leOfHom f)))
  map_id i := by
    apply action_hom_ext; intro x
    rcases i with ⟨_ | k, hi⟩ <;> rfl
  map_comp {i j k} f g := by
    apply action_hom_ext; intro x
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;> rcases k with ⟨_ | k, hk⟩
    · rfl
    · rfl
    · exact False.elim (Nat.not_succ_le_zero _ (Fin.le_def.mp hjk))
    · rfl
    · exact False.elim (Nat.not_succ_le_zero _ (Fin.le_def.mp hij))
    · exact False.elim (Nat.not_succ_le_zero _ (Fin.le_def.mp hij))
    · exact False.elim (Nat.not_succ_le_zero _ (Fin.le_def.mp hjk))
    · rfl

@[simp] theorem twoPtConstSimplexN_obj_zero (n : ℕ) (G : Type u) [Group G] :
    ((twoPtConstSimplexN n G).obj 0).V = FintypeCat.of (ULift.{u} Bool) := rfl

@[simp] theorem twoPtConstSimplexN_obj_succ (n : ℕ) (G : Type u) [Group G]
    (i : Fin (n + 1)) :
    ((twoPtConstSimplexN n G).obj i.succ).V = FintypeCat.of PUnit.{u + 1} := rfl

/-- Explicit $1$-simplex `twoPtConstSimplex G` having two trivial-action points at level $0$ and
one trivial-action point at level $1$. -/
@[expose]
def twoPtConstSimplex (G : Type u) [Group G] : SimplicialGSet 1 G :=
  twoPtConstSimplexN 0 G

lemma twoPtConstSimplex_def (G : Type u) [Group G] :
    twoPtConstSimplex G = twoPtConstSimplexN 0 G := by rfl

private lemma twoPtConstSimplexN_smul_eq (n : ℕ) (G : Type u) [Group G] (i : Fin (n + 2))
    (g : G) (x : ((twoPtConstSimplexN n G).obj i).V) : g • x = x := by
  rcases i with ⟨_ | k, hk⟩ <;> rfl

private noncomputable def unitIsoPullbackSingleton {n : ℕ} {G : Type u} [Group G]
    (b : Bool) (hS : ∀ g : G, ∀ x ∈ ({ULift.up b} : Set ((twoPtConstSimplexN n G).obj 0).V),
      g • x ∈ ({ULift.up b} : Set ((twoPtConstSimplexN n G).obj 0).V)) :
    unitSimplex (n + 1) G ≅
      pullbackSimplex (twoPtConstSimplexN n G) 0 {ULift.up b} hS := by
  let X := twoPtConstSimplexN n G
  let S : Set (X.obj 0).V := {ULift.up b}
  let P := pullbackSimplex X 0 S hS
  let eP := pullbackSimplexObjEquiv X 0 S hS
  let pt : ∀ j : Fin (n + 2), (P.obj j).V := fun j ↦
    match j with
    | ⟨0, _⟩ => (eP 0).symm ⟨ULift.up b, mem_pullbackPred_iff.mpr fun _ ↦ rfl⟩
    | ⟨k + 1, hk⟩ => (eP ⟨k + 1, hk⟩).symm ⟨PUnit.unit, mem_pullbackPred_iff.mpr fun hle ↦
        False.elim (Nat.not_succ_le_zero k (Fin.le_def.mp hle))⟩
  have huniq : ∀ (j : Fin (n + 2)) (y : (P.obj j).V), y = pt j := fun j y ↦ by
    apply (eP j).injective; apply Subtype.ext
    by_cases hj : j = 0
    · subst hj
      have hy := mem_pullbackPred_iff.mp (eP 0 y).2 le_rfl
      change ((X.map (homOfLE (le_refl (0 : Fin (n + 2))))).hom (eP 0 y).1) ∈ S at hy
      rw [map_refl_hom_apply] at hy
      change (eP 0 y).1 = ULift.up b at hy
      rw [hy]
      exact (congrArg Subtype.val ((eP 0).apply_symm_apply
        ⟨ULift.up b, mem_pullbackPred_iff.mpr fun _ ↦ rfl⟩)).symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      have h1 : (eP k.succ (pt k.succ)).1 = PUnit.unit :=
        congrArg Subtype.val ((eP k.succ).apply_symm_apply _)
      have h2 : (eP k.succ y).1 = (PUnit.unit : PUnit.{u + 1}) :=
        Subsingleton.elim (α := PUnit.{u + 1}) _ _
      exact h2.trans h1.symm
  exact
    { hom :=
        { app := fun j ↦
            { hom := FintypeCat.homMk (fun _ ↦ pt j)
              comm := fun g ↦ FintypeCat.hom_ext _ _ fun _ ↦ (huniq j _).symm }
          naturality := fun _ j _ ↦ action_hom_ext fun _ ↦ (huniq j _).symm }
      inv :=
        { app := fun _ ↦ { hom := FintypeCat.homMk (fun _ ↦ PUnit.unit), comm := fun _ ↦ rfl }
          naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
      hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
      inv_hom_id := natTrans_ext_val fun j y ↦ (huniq j y).symm }

/-- The $(n + 1, G)$-simplex `twoPtConstSimplexN n G` admits a proper (non-empty) $0$-decomposition
into two copies of `unitSimplex (n + 1) G`. -/
theorem isProperDecompTriple_twoPtConstSimplexN (n : ℕ) (G : Type u) [Group G] :
    IsProperDecompTriple (twoPtConstSimplexN n G) (unitSimplex (n + 1) G)
      (unitSimplex (n + 1) G) := by
  let X := twoPtConstSimplexN n G
  let S : Set (X.obj 0).V := {ULift.up true}
  let T : Set (X.obj 0).V := {ULift.up false}
  have hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S := fun g x hx ↦ by
    rw [twoPtConstSimplexN_smul_eq]; exact hx
  have hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T := fun g x hx ↦ by
    rw [twoPtConstSimplexN_smul_eq]; exact hx
  have hc : IsCompl S T := by
    refine ⟨Set.disjoint_iff.mpr ?_, ?_⟩
    · rintro x ⟨hxS, hxT⟩
      have h1 : x = ULift.up true := hxS
      have h2 : x = ULift.up false := hxT
      cases h1.symm.trans h2
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      rintro ⟨_ | _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
  exact isProperDecompTriple_iff.mpr ⟨0, S, T, ⟨ULift.up true, rfl⟩, ⟨ULift.up false, rfl⟩,
    isDecompAt_iff.mpr ⟨hS, hT, hc,
      ⟨unitIsoPullbackSingleton true hS⟩, ⟨unitIsoPullbackSingleton false hT⟩⟩⟩

/-- The $1$-simplex `twoPtConstSimplex G` admits a proper (non-empty) $0$-decomposition into two
copies of `unitSimplex 1 G`. -/
theorem isProperDecompTriple_twoPtConstSimplex (G : Type u) [Group G] :
    IsProperDecompTriple (twoPtConstSimplex G) (unitSimplex 1 G) (unitSimplex 1 G) :=
  isProperDecompTriple_twoPtConstSimplexN 0 G

private lemma card_zero_iso {n : ℕ} {G : Type u} [Group G] {X Y : SimplicialGSet n G}
    (h : Nonempty (X ≅ Y)) : (Nat.card (X.obj 0).V : ℤ) = (Nat.card (Y.obj 0).V : ℤ) := by
  rcases h with ⟨e⟩
  exact congrArg Nat.cast <| Nat.card_congr
    { toFun := (e.hom.app 0).hom
      invFun := (e.inv.app 0).hom
      left_inv := fun x ↦
        ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.hom_inv_id_app 0)) x
      right_inv := fun y ↦
        ConcreteCategory.congr_hom (congrArg Action.Hom.hom (e.inv_hom_id_app 0)) y }

private lemma card_zero_decomp {n : ℕ} {G : Type u} [Group G] {X A B : SimplicialGSet n G}
    (h : IsDecompTriple X A B) :
    (Nat.card (X.obj 0).V : ℤ) =
      (Nat.card (A.obj 0).V : ℤ) + (Nat.card (B.obj 0).V : ℤ) := by
  classical
  rcases isDecompTriple_iff.mp h with ⟨i, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  rw [card_zero_iso ⟨eA⟩, card_zero_iso ⟨eB⟩]
  let PA := pullbackSimplex X i S hS
  let PB := pullbackSimplex X i T hT
  let ePA := pullbackSimplexObjEquiv X i S hS 0
  let ePB := pullbackSimplexObjEquiv X i T hT 0
  have hu : S ∪ T = Set.univ := by rw [hc.codisjoint.eq_top, Set.top_eq_univ]
  have hle : ∀ {h0i : 0 ≤ i}, homOfLE h0i = homOfLE (Fin.zero_le i) :=
    fun {_} ↦ Subsingleton.elim _ _
  let e : (PA.obj 0).V ⊕ (PB.obj 0).V ≃ (X.obj 0).V :=
    { toFun := Sum.elim (fun a ↦ (ePA a).1) (fun b ↦ (ePB b).1)
      invFun := fun x ↦
        if hx : (X.map (homOfLE (Fin.zero_le i))).hom x ∈ S then
          Sum.inl (ePA.symm ⟨x, mem_pullbackPred_iff.mpr fun _ ↦ by rwa [hle]⟩)
        else
          Sum.inr (ePB.symm ⟨x, mem_pullbackPred_iff.mpr fun _ ↦ by
            have hmem : (X.map (homOfLE (Fin.zero_le i))).hom x ∈ S ∪ T := by
              rw [hu]; exact Set.mem_univ _
            rw [hle]; exact hmem.resolve_left hx⟩)
      left_inv := by
        rintro (a | b) <;> dsimp
        · have haS := mem_pullbackPred_iff.mp (ePA a).2 (Fin.zero_le i)
          split_ifs with h'
          · exact congrArg Sum.inl (ePA.injective (Subtype.ext (congrArg Subtype.val
              (ePA.apply_symm_apply _))))
          · exact (h' haS).elim
        · have hbT := mem_pullbackPred_iff.mp (ePB b).2 (Fin.zero_le i)
          have hbS : (X.map (homOfLE (Fin.zero_le i))).hom (ePB b).1 ∉ S := fun hSm ↦
            Set.disjoint_iff.mp hc.disjoint ⟨hSm, hbT⟩
          split_ifs with h'
          · exact (hbS h').elim
          · exact congrArg Sum.inr (ePB.injective (Subtype.ext (congrArg Subtype.val
              (ePB.apply_symm_apply _))))
      right_inv := fun x ↦ by
        dsimp; split_ifs
        · exact congrArg Subtype.val (ePA.apply_symm_apply _)
        · exact congrArg Subtype.val (ePB.apply_symm_apply _) }
  rw [← Int.natCast_add, ← Nat.card_sum, Nat.card_congr e.symm]

private noncomputable def cardZeroAddHom (n : ℕ) (G : Type u) [Group G] :
    SimplicialBurnside n G →+ ℤ :=
  liftAddMonoidHom (fun X ↦ (Nat.card (X.obj 0).V : ℤ)) card_zero_iso card_zero_decomp

private noncomputable def properCardZeroAddHom (n : ℕ) (G : Type u) [Group G] :
    ProperSimplicialBurnside n G →+ ℤ :=
  properLiftAddMonoidHom (fun X ↦ (Nat.card (X.obj 0).V : ℤ)) card_zero_iso
    (fun h ↦ card_zero_decomp h.toDecompTriple)

private lemma properCardZeroAddHom_properPi (n : ℕ) (G : Type u) [Group G]
    (X : SimplicialGSet n G) :
    properCardZeroAddHom n G (properPi X) = (Nat.card (X.obj 0).V : ℤ) :=
  properLiftAddMonoidHom_properPi _ card_zero_iso (fun h ↦ card_zero_decomp h.toDecompTriple) X

private noncomputable def isoUnitOfSubsingleton {m : ℕ} {G : Type u} [Group G]
    (Y : SimplicialGSet m G) (hsub : ∀ k : Fin (m + 1), Subsingleton (Y.obj k).V)
    (hne : ∀ k : Fin (m + 1), Nonempty (Y.obj k).V) : Y ≅ unitSimplex m G where
  hom := (isTerminalUnitSimplex m G).from Y
  inv :=
    { app := fun k ↦
        { hom := FintypeCat.homMk (fun _ ↦ Classical.arbitrary (Y.obj k).V)
          comm := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ @Subsingleton.elim _ (hsub k) _ _ }
      naturality := fun _ k₂ _ ↦ action_hom_ext fun _ ↦ @Subsingleton.elim _ (hsub k₂) _ _ }
  hom_inv_id := natTrans_ext_val fun k _ ↦ @Subsingleton.elim _ (hsub k) _ _
  inv_hom_id := natTrans_ext_val fun _ _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _

/-- In `SimplicialBurnside (n + 1) G`, `twoPtConstSimplexN n G` represents `2 = 1 + 1`. -/
theorem pi_twoPtConstSimplexN_eq_two (n : ℕ) (G : Type u) [Group G] :
    pi (twoPtConstSimplexN n G) =
      pi (unitSimplex (n + 1) G) + pi (unitSimplex (n + 1) G) :=
  pi_eq_add_of_isDecompTriple (isProperDecompTriple_twoPtConstSimplexN n G).toDecompTriple

/-- Under the face functor $d_0$, `twoPtConstSimplex G` maps to `1` while the split summands
`unitSimplex 1 G` map to `1 + 1 ≠ 1` in $B_0(G)$. -/
theorem pi_faceZero_twoPtConstSimplex_ne (G : Type u) [Group G] :
    pi ((faceFunctor 0).obj (twoPtConstSimplex G)) ≠
      pi ((faceFunctor 0).obj (unitSimplex 1 G)) + pi ((faceFunctor 0).obj (unitSimplex 1 G)) := by
  intro heq
  let Y := (faceFunctor (G := G) 0).obj (twoPtConstSimplex G)
  have h1 : Y ≅ unitSimplex 0 G := isoUnitOfSubsingleton Y
    (fun k ↦ by
      rw [faceFunctor_obj_obj, Fin.eq_zero k, twoPtConstSimplex_def,
        show (0 : Fin 2).succAbove 0 = (0 : Fin 1).succ from rfl, twoPtConstSimplexN_obj_succ]
      infer_instance)
    (fun k ↦ by
      rw [faceFunctor_obj_obj, Fin.eq_zero k, twoPtConstSimplex_def,
        show (0 : Fin 2).succAbove 0 = (0 : Fin 1).succ from rfl, twoPtConstSimplexN_obj_succ]
      exact ⟨PUnit.unit⟩)
  change pi Y = _ at heq
  rw [pi_congr h1] at heq
  have hcard := congrArg (cardZeroAddHom 0 G) heq
  rw [map_add] at hcard
  simp only [cardZeroAddHom, liftAddMonoidHom_pi] at hcard
  have hU0 : Nat.card ((unitSimplex 0 G).obj 0).V = 1 := by
    rw [unitSimplex_obj_V]; exact Nat.card_unique
  have hF0 : Nat.card (((faceFunctor (G := G) 0).obj (unitSimplex 1 G)).obj 0).V = 1 := by
    rw [faceFunctor_obj_obj, unitSimplex_obj_V]; exact Nat.card_unique
  rw [hU0, hF0] at hcard
  omega

/-- No map $F : B_{n+1}(G) \to B_m(G)$ can agree with precomposition along a monotone map
$f : [m] \to [n + 1]$ satisfying $f(0) \neq 0$ (refuting the unguarded $\Delta$-functoriality
claim in Remark 2.18). -/
theorem not_exists_precomp_descent_of_zero_ne {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk (n + 1))
    (hf : f.toOrderHom 0 ≠ 0) (G : Type u) [Group G] :
    ¬ ∃ F : SimplicialBurnside (n + 1) G → SimplicialBurnside m G,
      ∀ X : SimplicialGSet (n + 1) G, F (pi X) = pi ((precompSimplexFunctor f).obj X) := by
  rintro ⟨F, hF⟩
  have hEq : pi (twoPtConstSimplexN n G) =
      pi (coprodSimplex (unitSimplex (n + 1) G) (unitSimplex (n + 1) G)) := by
    rw [pi_twoPtConstSimplexN_eq_two, pi_coprodSimplex]
  have hFeq := congrArg F hEq
  rw [hF, hF] at hFeq
  have hcard := congrArg (cardZeroAddHom m G) hFeq
  simp only [cardZeroAddHom, liftAddMonoidHom_pi, precompSimplexFunctor_obj_obj] at hcard
  have hL : Nat.card ((twoPtConstSimplexN n G).obj (f.toOrderHom 0)).V = 1 := by
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hf
    rw [← hk, twoPtConstSimplexN_obj_succ]
    exact Nat.card_unique
  have hR : Nat.card ((coprodSimplex (unitSimplex (n + 1) G) (unitSimplex (n + 1) G)).obj
      (f.toOrderHom 0)).V = 2 := by
    rw [coprodSimplex_obj_V, unitSimplex_obj_V]
    change Nat.card (PUnit.{u + 1} ⊕ PUnit.{u + 1}) = 2
    rw [Nat.card_sum, Nat.card_unique]
  rw [hL, hR] at hcard
  omega

/-- The face functor $d_0 : \mathcal{C}_1^G \to \mathcal{C}_0^G$ does not descend to a map
$B_1(G) \to B_0(G)$ (refuting the $j = 0$ case of Prop. 2.13). -/
theorem not_exists_faceZero_descent (G : Type u) [Group G] :
    ¬ ∃ d₀ : SimplicialBurnside 1 G → SimplicialBurnside 0 G,
      ∀ X : SimplicialGSet 1 G, d₀ (pi X) = pi ((faceFunctor 0).obj X) := by
  rintro ⟨d₀, hd⟩
  have hEq : pi (twoPtConstSimplex G) =
      pi (coprodSimplex (unitSimplex 1 G) (unitSimplex 1 G)) := by
    rw [twoPtConstSimplex_def, pi_twoPtConstSimplexN_eq_two, pi_coprodSimplex]
  have hdEq := congrArg d₀ hEq
  rw [hd, hd] at hdEq
  have hcard := congrArg (cardZeroAddHom 0 G) hdEq
  simp only [cardZeroAddHom, liftAddMonoidHom_pi, faceFunctor_obj_obj] at hcard
  have hL : Nat.card ((twoPtConstSimplex G).obj ((0 : Fin 2).succAbove 0)).V = 1 := by
    rw [twoPtConstSimplex_def,
      show (0 : Fin 2).succAbove 0 = (0 : Fin 1).succ from rfl, twoPtConstSimplexN_obj_succ]
    exact Nat.card_unique
  have hR : Nat.card ((coprodSimplex (unitSimplex 1 G) (unitSimplex 1 G)).obj
      ((0 : Fin 2).succAbove 0)).V = 2 := by
    rw [coprodSimplex_obj_V, unitSimplex_obj_V]
    change Nat.card (PUnit.{u + 1} ⊕ PUnit.{u + 1}) = 2
    rw [Nat.card_sum, Nat.card_unique]
  rw [hL, hR] at hcard
  omega

private theorem isProperDecompTriple_coprodUnit (G : Type u) [Group G] :
    IsProperDecompTriple (coprodSimplex (unitSimplex 1 G) (unitSimplex 1 G))
      (unitSimplex 1 G) (unitSimplex 1 G) := by
  let U := unitSimplex 1 G
  let X := coprodSimplex U U
  let i : Fin 2 := 1
  let S : Set (X.obj i).V := Set.range Sum.inl
  let T : Set (X.obj i).V := Set.range Sum.inr
  have hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S := by rintro g _ ⟨a, rfl⟩; exact ⟨g • a, rfl⟩
  have hT : ∀ g : G, ∀ x ∈ T, g • x ∈ T := by rintro g _ ⟨b, rfl⟩; exact ⟨g • b, rfl⟩
  have hc : IsCompl S T := by
    refine ⟨Set.disjoint_iff.mpr ?_, ?_⟩
    · rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩; cases h
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      rintro (a | b) <;> [exact Or.inl ⟨a, rfl⟩; exact Or.inr ⟨b, rfl⟩]
  let PA := pullbackSimplex X i S hS
  let PB := pullbackSimplex X i T hT
  let ePA := pullbackSimplexObjEquiv X i S hS
  let ePB := pullbackSimplexObjEquiv X i T hT
  have hA_uniq : ∀ (j : Fin 2) (y : (PA.obj j).V),
      y = (ePA j).symm ⟨Sum.inl PUnit.unit,
        mem_pullbackPred_iff.mpr fun _ ↦ ⟨PUnit.unit, rfl⟩⟩ := fun j y ↦ by
    apply (ePA j).injective; apply Subtype.ext
    have hy := mem_pullbackPred_iff.mp (ePA j y).2 (Fin.le_last j)
    change ((X.map (homOfLE (Fin.le_last j))).hom (ePA j y).1) ∈ S at hy
    dsimp only [X] at hy
    have hrhs : ((ePA j) ((ePA j).symm ⟨Sum.inl PUnit.unit,
        mem_pullbackPred_iff.mpr fun _ ↦ ⟨PUnit.unit, rfl⟩⟩)).1 = Sum.inl PUnit.unit :=
      congrArg Subtype.val ((ePA j).apply_symm_apply _)
    rw [hrhs]
    rcases hval : (ePA j y).1 with a | b
    · exact congrArg Sum.inl (Subsingleton.elim (α := PUnit.{u + 1}) a PUnit.unit)
    · rw [hval, coprodSimplex_map_hom_inr] at hy
      rcases hy with ⟨_, hab⟩
      cases hab
  have hB_uniq : ∀ (j : Fin 2) (y : (PB.obj j).V),
      y = (ePB j).symm ⟨Sum.inr PUnit.unit,
        mem_pullbackPred_iff.mpr fun _ ↦ ⟨PUnit.unit, rfl⟩⟩ := fun j y ↦ by
    apply (ePB j).injective; apply Subtype.ext
    have hy := mem_pullbackPred_iff.mp (ePB j y).2 (Fin.le_last j)
    change ((X.map (homOfLE (Fin.le_last j))).hom (ePB j y).1) ∈ T at hy
    dsimp only [X] at hy
    have hrhs : ((ePB j) ((ePB j).symm ⟨Sum.inr PUnit.unit,
        mem_pullbackPred_iff.mpr fun _ ↦ ⟨PUnit.unit, rfl⟩⟩)).1 = Sum.inr PUnit.unit :=
      congrArg Subtype.val ((ePB j).apply_symm_apply _)
    rw [hrhs]
    rcases hval : (ePB j y).1 with a | b
    · rw [hval, coprodSimplex_map_hom_inl] at hy
      rcases hy with ⟨_, hab⟩
      cases hab
    · exact congrArg Sum.inr (Subsingleton.elim (α := PUnit.{u + 1}) b PUnit.unit)
  have eA : U ≅ PA :=
    { hom :=
        { app := fun j ↦
            { hom := FintypeCat.homMk fun _ ↦
                (ePA j).symm ⟨Sum.inl PUnit.unit,
                  mem_pullbackPred_iff.mpr fun _ ↦ ⟨PUnit.unit, rfl⟩⟩
              comm := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ (hA_uniq j _).symm }
          naturality := fun _ j _ ↦ action_hom_ext fun _ ↦ (hA_uniq j _).symm }
      inv :=
        { app := fun _ ↦ { hom := FintypeCat.homMk (fun _ ↦ PUnit.unit), comm := fun _ ↦ rfl }
          naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
      hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
      inv_hom_id := natTrans_ext_val fun j y ↦ (hA_uniq j y).symm }
  have eB : U ≅ PB :=
    { hom :=
        { app := fun j ↦
            { hom := FintypeCat.homMk fun _ ↦
                (ePB j).symm ⟨Sum.inr PUnit.unit,
                  mem_pullbackPred_iff.mpr fun _ ↦ ⟨PUnit.unit, rfl⟩⟩
              comm := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ (hB_uniq j _).symm }
          naturality := fun _ j _ ↦ action_hom_ext fun _ ↦ (hB_uniq j _).symm }
      inv :=
        { app := fun _ ↦ { hom := FintypeCat.homMk (fun _ ↦ PUnit.unit), comm := fun _ ↦ rfl }
          naturality := fun _ _ _ ↦ action_hom_ext fun _ ↦ rfl }
      hom_inv_id := natTrans_ext_val fun _ _ ↦ rfl
      inv_hom_id := natTrans_ext_val fun j y ↦ (hB_uniq j y).symm }
  exact isProperDecompTriple_iff.mpr ⟨i, S, T, ⟨Sum.inl PUnit.unit, PUnit.unit, rfl⟩,
    ⟨Sum.inr PUnit.unit, PUnit.unit, rfl⟩,
    isDecompAt_iff.mpr ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩⟩

/-- Even on the unamended proper-decomposition Burnside group, the face functor $d_0$ does not
descend to a map `ProperSimplicialBurnside 1 G → ProperSimplicialBurnside 0 G`. -/
theorem not_exists_properFaceZero_descent (G : Type u) [Group G] :
    ¬ ∃ d₀ : ProperSimplicialBurnside 1 G → ProperSimplicialBurnside 0 G,
      ∀ X : SimplicialGSet 1 G, d₀ (properPi X) = properPi ((faceFunctor 0).obj X) := by
  rintro ⟨d₀, hd⟩
  have h1 : properPi (twoPtConstSimplex G) =
      properPi (unitSimplex 1 G) + properPi (unitSimplex 1 G) :=
    properPi_eq_add_of_isProperDecompTriple (isProperDecompTriple_twoPtConstSimplex G)
  have h2 : properPi (coprodSimplex (unitSimplex 1 G) (unitSimplex 1 G)) =
      properPi (unitSimplex 1 G) + properPi (unitSimplex 1 G) :=
    properPi_eq_add_of_isProperDecompTriple (isProperDecompTriple_coprodUnit G)
  have hdEq := congrArg d₀ (h1.trans h2.symm)
  rw [hd, hd] at hdEq
  have hcard := congrArg (properCardZeroAddHom 0 G) hdEq
  rw [properCardZeroAddHom_properPi, properCardZeroAddHom_properPi,
    faceFunctor_obj_obj, faceFunctor_obj_obj] at hcard
  have hL : Nat.card ((twoPtConstSimplex G).obj ((0 : Fin 2).succAbove 0)).V = 1 := by
    rw [twoPtConstSimplex_def,
      show (0 : Fin 2).succAbove 0 = (0 : Fin 1).succ from rfl, twoPtConstSimplexN_obj_succ]
    exact Nat.card_unique
  have hR : Nat.card ((coprodSimplex (unitSimplex 1 G) (unitSimplex 1 G)).obj
      ((0 : Fin 2).succAbove 0)).V = 2 := by
    rw [coprodSimplex_obj_V, unitSimplex_obj_V]
    change Nat.card (PUnit.{u + 1} ⊕ PUnit.{u + 1}) = 2
    rw [Nat.card_sum, Nat.card_unique]
  rw [hL, hR] at hcard
  omega

/-- Concrete witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ of the non-descent of $d_0$ and
general monotone precomposition maps with $f(0) \neq 0$. -/
theorem faceZero_precomp_disproof_perm_fin3 :
    (¬ ∃ d₀ : SimplicialBurnside 1 (Equiv.Perm (Fin 3)) →
        SimplicialBurnside 0 (Equiv.Perm (Fin 3)),
      ∀ X : SimplicialGSet 1 (Equiv.Perm (Fin 3)), d₀ (pi X) = pi ((faceFunctor 0).obj X)) ∧
    (¬ ∃ d₀ : ProperSimplicialBurnside 1 (Equiv.Perm (Fin 3)) →
        ProperSimplicialBurnside 0 (Equiv.Perm (Fin 3)),
      ∀ X : SimplicialGSet 1 (Equiv.Perm (Fin 3)),
        d₀ (properPi X) = properPi ((faceFunctor 0).obj X)) ∧
    (∀ {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk (n + 1)),
      f.toOrderHom 0 ≠ 0 →
      ¬ ∃ F : SimplicialBurnside (n + 1) (Equiv.Perm (Fin 3)) →
          SimplicialBurnside m (Equiv.Perm (Fin 3)),
        ∀ X : SimplicialGSet (n + 1) (Equiv.Perm (Fin 3)),
          F (pi X) = pi ((precompSimplexFunctor f).obj X)) :=
  ⟨not_exists_faceZero_descent (Equiv.Perm (Fin 3)),
    not_exists_properFaceZero_descent (Equiv.Perm (Fin 3)),
    fun f hf ↦ not_exists_precomp_descent_of_zero_ne f hf (Equiv.Perm (Fin 3))⟩

end FaceZeroAndPrecompDisproof

/-! ### Counterexample 3: Reverse implication of Proposition 5.6 at $n = 1$ -/

section Prop56ReverseCounterexample

private def inlPermHom : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin 5 ⊕ Fin 5) :=
  (Equiv.Perm.sumCongrHom (Fin 5) (Fin 5)).comp
    (MonoidHom.inl (Equiv.Perm (Fin 5)) (Equiv.Perm (Fin 5)))

private def inrPermHom : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin 5 ⊕ Fin 5) :=
  (Equiv.Perm.sumCongrHom (Fin 5) (Fin 5)).comp
    (MonoidHom.inr (Equiv.Perm (Fin 5)) (Equiv.Perm (Fin 5)))

private def inlA5 : Subgroup (Equiv.Perm (Fin 5 ⊕ Fin 5)) :=
  (alternatingGroup (Fin 5)).map inlPermHom

private def inrA5 : Subgroup (Equiv.Perm (Fin 5 ⊕ Fin 5)) :=
  (alternatingGroup (Fin 5)).map inrPermHom

private def swapPerm : Equiv.Perm (Fin 5 ⊕ Fin 5) :=
  Equiv.sumComm (Fin 5) (Fin 5)

/-- The finite group $(A_5 \times A_5) \rtimes C_2 \le \mathrm{Perm}(\mathrm{Fin}\, 5 \oplus
\mathrm{Fin}\, 5)$ generated by the two $A_5$ factors and the factor-swapping involution. -/
def wreathA5C2 : Subgroup (Equiv.Perm (Fin 5 ⊕ Fin 5)) :=
  inlA5 ⊔ inrA5 ⊔ Subgroup.closure {swapPerm}

/-- The first $A_5$ factor inside `wreathA5C2`. -/
def wreathBot : Subgroup ↥wreathA5C2 :=
  inlA5.subgroupOf wreathA5C2

/-- The index-$2$ normal subgroup $A_5 \times A_5$ inside `wreathA5C2`. -/
def wreathMid : Subgroup ↥wreathA5C2 :=
  (inlA5 ⊔ inrA5).subgroupOf wreathA5C2

/-- The $1$-slice $(A_5 \times \{1\}, (A_5 \times A_5) \rtimes C_2)$ of `wreathA5C2`. -/
def wreathSliceTop : Slice 1 ↥wreathA5C2 where
  toFun i := if i = 0 then wreathBot else ⊤
  monotone' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all

/-- The $1$-slice $(A_5 \times \{1\}, A_5 \times A_5)$ of `wreathA5C2`. -/
def wreathSliceMid : Slice 1 ↥wreathA5C2 where
  toFun i := if i = 0 then wreathBot else wreathMid
  monotone' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [wreathBot, wreathMid, Subgroup.subgroupOf_mono]

private lemma swapPerm_mul_self : swapPerm * swapPerm = 1 := by
  ext (i | i) <;> rfl

private lemma swapPerm_inv : swapPerm⁻¹ = swapPerm := by
  ext (i | i) <;> rfl

private lemma swapPerm_conj_inl (σ : Equiv.Perm (Fin 5)) :
    swapPerm * inlPermHom σ * swapPerm = inrPermHom σ := by
  ext (i | i) <;> rfl

private lemma swapPerm_conj_inr (σ : Equiv.Perm (Fin 5)) :
    swapPerm * inrPermHom σ * swapPerm = inlPermHom σ := by
  ext (i | i) <;> rfl

private lemma inlPermHom_comm_inrPermHom (σ τ : Equiv.Perm (Fin 5)) :
    inlPermHom σ * inrPermHom τ = inrPermHom τ * inlPermHom σ := by
  ext (i | i) <;> rfl

private def preservesSummands : Subgroup (Equiv.Perm (Fin 5 ⊕ Fin 5)) where
  carrier := { σ | ∀ x : Fin 5 ⊕ Fin 5, (σ x).isLeft = x.isLeft }
  one_mem' _ := rfl
  mul_mem' h1 h2 x := (h1 _).trans (h2 x)
  inv_mem' {σ} h x := by
    have hx := h (σ⁻¹ x)
    have hinv : σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ x
    rw [hinv] at hx
    exact hx.symm

private lemma base_le_preservesSummands : inlA5 ⊔ inrA5 ≤ preservesSummands := by
  refine sup_le ?_ ?_
  · rintro _ ⟨σ, _, rfl⟩ (i | i) <;> rfl
  · rintro _ ⟨σ, _, rfl⟩ (i | i) <;> rfl

private lemma swapPerm_notMem_base : swapPerm ∉ inlA5 ⊔ inrA5 := fun h ↦
  Bool.false_ne_true (base_le_preservesSummands h (Sum.inl 0))

private lemma conj_swapPerm_mem_base {x : Equiv.Perm (Fin 5 ⊕ Fin 5)} (hx : x ∈ inlA5 ⊔ inrA5) :
    swapPerm * x * swapPerm ∈ inlA5 ⊔ inrA5 := by
  have hle : inlA5 ⊔ inrA5 ≤ (inlA5 ⊔ inrA5).comap (MulAut.conj swapPerm).toMonoidHom := by
    refine sup_le ?_ ?_
    · rintro _ ⟨σ, hσ, rfl⟩
      change swapPerm * inlPermHom σ * swapPerm⁻¹ ∈ inlA5 ⊔ inrA5
      rw [swapPerm_inv, swapPerm_conj_inl]
      exact Subgroup.mem_sup_right ⟨σ, hσ, rfl⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      change swapPerm * inrPermHom σ * swapPerm⁻¹ ∈ inlA5 ⊔ inrA5
      rw [swapPerm_inv, swapPerm_conj_inr]
      exact Subgroup.mem_sup_left ⟨σ, hσ, rfl⟩
  simpa [MulAut.conj_apply, swapPerm_inv] using hle hx

private def twoCosetSubgroup : Subgroup (Equiv.Perm (Fin 5 ⊕ Fin 5)) where
  carrier := { g | g ∈ inlA5 ⊔ inrA5 ∨ swapPerm * g ∈ inlA5 ⊔ inrA5 }
  one_mem' := Or.inl (inlA5 ⊔ inrA5).one_mem
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl ((inlA5 ⊔ inrA5).mul_mem ha hb)
    · refine Or.inr ?_
      have heq : swapPerm * (a * b) = (swapPerm * a * swapPerm) * (swapPerm * b) := by
        calc swapPerm * (a * b) = swapPerm * a * 1 * b := by group
          _ = swapPerm * a * (swapPerm * swapPerm) * b := by rw [swapPerm_mul_self]
          _ = (swapPerm * a * swapPerm) * (swapPerm * b) := by group
      rw [heq]
      exact (inlA5 ⊔ inrA5).mul_mem (conj_swapPerm_mem_base ha) hb
    · refine Or.inr ?_
      rw [← mul_assoc]
      exact (inlA5 ⊔ inrA5).mul_mem ha hb
    · refine Or.inl ?_
      have heq : a * b = (swapPerm * (swapPerm * a) * swapPerm) * (swapPerm * b) := by
        calc a * b = 1 * a * 1 * b := by group
          _ = (swapPerm * swapPerm) * a * (swapPerm * swapPerm) * b := by rw [swapPerm_mul_self]
          _ = (swapPerm * (swapPerm * a) * swapPerm) * (swapPerm * b) := by group
      rw [heq]
      exact (inlA5 ⊔ inrA5).mul_mem (conj_swapPerm_mem_base ha) hb
  inv_mem' {a} ha := by
    rcases ha with ha | ha
    · exact Or.inl ((inlA5 ⊔ inrA5).inv_mem ha)
    · refine Or.inr ?_
      have heq : swapPerm * a⁻¹ = swapPerm * (swapPerm * a)⁻¹ * swapPerm := by
        calc swapPerm * a⁻¹ = swapPerm * a⁻¹ * 1 := by group
          _ = swapPerm * a⁻¹ * (swapPerm⁻¹ * swapPerm) := by simp
          _ = swapPerm * (swapPerm * a)⁻¹ * swapPerm := by rw [mul_inv_rev]; group
      rw [heq]
      exact conj_swapPerm_mem_base ((inlA5 ⊔ inrA5).inv_mem ha)

private lemma wreathA5C2_le_twoCosetSubgroup : wreathA5C2 ≤ twoCosetSubgroup := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun x hx ↦ Or.inl (Subgroup.mem_sup_left hx)
  · exact fun x hx ↦ Or.inl (Subgroup.mem_sup_right hx)
  · rw [Subgroup.closure_le]
    rintro _ rfl
    exact Or.inr (by rw [swapPerm_mul_self]; exact (inlA5 ⊔ inrA5).one_mem)

private def swapWG : ↥wreathA5C2 :=
  ⟨swapPerm, Subgroup.mem_sup_right (Subgroup.subset_closure rfl)⟩

private lemma swapWG_mul_self : swapWG * swapWG = 1 :=
  Subtype.ext swapPerm_mul_self

private lemma swapWG_notMem_wreathMid : swapWG ∉ wreathMid :=
  swapPerm_notMem_base

private lemma mem_or_swap_mem_wreathMid (g : ↥wreathA5C2) :
    g ∈ wreathMid ∨ swapWG * g ∈ wreathMid :=
  wreathA5C2_le_twoCosetSubgroup g.2

private instance instNormalWreathMid : wreathMid.Normal := by
  refine ⟨fun {n} hn g ↦ ?_⟩
  rcases mem_or_swap_mem_wreathMid g with hg | hsg
  · exact wreathMid.mul_mem (wreathMid.mul_mem hg hn) (wreathMid.inv_mem hg)
  · let h : ↥wreathA5C2 := swapWG * g
    have hg_eq : g = swapWG * h := by
      dsimp only [h]; rw [← mul_assoc, swapWG_mul_self, one_mul]
    have hconj : h * n * h⁻¹ ∈ wreathMid :=
      wreathMid.mul_mem (wreathMid.mul_mem hsg hn) (wreathMid.inv_mem hsg)
    change (g * n * g⁻¹).1 ∈ inlA5 ⊔ inrA5
    have heq : (g * n * g⁻¹).1 = swapPerm * (h * n * h⁻¹).1 * swapPerm := by
      rw [hg_eq, mul_inv_rev, show swapWG⁻¹ = swapWG from Subtype.ext swapPerm_inv]
      simp [swapWG, mul_assoc]
    rw [heq]
    exact conj_swapPerm_mem_base hconj

private lemma isSolvable_top_quot_wreathMid :
    Group.IsSolvable ((⊤ : Subgroup ↥wreathA5C2) ⧸ wreathMid.subgroupOf ⊤) := by
  let _ : (wreathMid.subgroupOf (⊤ : Subgroup ↥wreathA5C2)).Normal := inferInstance
  let q0 : (⊤ : Subgroup ↥wreathA5C2) ⧸ wreathMid.subgroupOf ⊤ :=
    QuotientGroup.mk ⟨swapWG, trivial⟩
  have htrich : ∀ a : (⊤ : Subgroup ↥wreathA5C2) ⧸ wreathMid.subgroupOf ⊤, a = 1 ∨ a = q0 := by
    intro a
    induction a using QuotientGroup.induction_on with | _ x =>
    rcases mem_or_swap_mem_wreathMid x.1 with hx | hsx
    · left; exact (QuotientGroup.eq_one_iff _).mpr hx
    · right
      symm
      rw [QuotientGroup.eq]
      change (swapWG⁻¹ * x.1) ∈ wreathMid
      rw [show swapWG⁻¹ = swapWG from Subtype.ext swapPerm_inv]
      exact hsx
  refine Group.isSolvable_of_comm fun a b ↦ ?_
  rcases htrich a with rfl | rfl <;> rcases htrich b with rfl | rfl <;> simp

private lemma commutator_inlA5 : ⁅inlA5, inlA5⁆ = inlA5 := by
  dsimp only [inlA5]
  rw [← Subgroup.map_commutator, commutator_alternatingGroup_eq_self (by simp)]

private lemma commutator_inrA5 : ⁅inrA5, inrA5⁆ = inrA5 := by
  dsimp only [inrA5]
  rw [← Subgroup.map_commutator, commutator_alternatingGroup_eq_self (by simp)]

private lemma derivedResidual_wreathBot : derivedResidual wreathBot = wreathBot := by
  refine derivedResidual_eq_self_of_perfect wreathBot ?_
  apply Subgroup.map_injective wreathA5C2.subtype_injective
  have hle : inlA5 ≤ wreathA5C2 := le_sup_left.trans le_sup_left
  dsimp only [wreathBot]
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hle, commutator_inlA5]

private lemma derivedResidual_wreathMid : derivedResidual wreathMid = wreathMid := by
  refine derivedResidual_eq_self_of_perfect wreathMid ?_
  apply Subgroup.map_injective wreathA5C2.subtype_injective
  have hle : inlA5 ⊔ inrA5 ≤ wreathA5C2 := le_sup_left
  dsimp only [wreathMid]
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hle]
  have h1 : inlA5 ≤ ⁅inlA5 ⊔ inrA5, inlA5 ⊔ inrA5⁆ := by
    have h : ⁅inlA5, inlA5⁆ ≤ ⁅inlA5 ⊔ inrA5, inlA5 ⊔ inrA5⁆ :=
      Subgroup.commutator_mono le_sup_left le_sup_left
    rwa [commutator_inlA5] at h
  have h2 : inrA5 ≤ ⁅inlA5 ⊔ inrA5, inlA5 ⊔ inrA5⁆ := by
    have h : ⁅inrA5, inrA5⁆ ≤ ⁅inlA5 ⊔ inrA5, inlA5 ⊔ inrA5⁆ :=
      Subgroup.commutator_mono le_sup_right le_sup_right
    rwa [commutator_inrA5] at h
  refine le_antisymm ?_ (sup_le h1 h2)
  exact Subgroup.commutator_le.mpr fun a ha b hb ↦ by
    rw [commutatorElement_def]
    exact (inlA5 ⊔ inrA5).mul_mem
      ((inlA5 ⊔ inrA5).mul_mem ((inlA5 ⊔ inrA5).mul_mem ha hb)
        ((inlA5 ⊔ inrA5).inv_mem ha))
      ((inlA5 ⊔ inrA5).inv_mem hb)

private lemma derivedResidual_top_wreathA5C2 :
    derivedResidual (⊤ : Subgroup ↥wreathA5C2) = wreathMid := by
  have hsolv := isSolvable_top_quot_wreathMid
  rw [← derivedResidual_eq_of_normal_isSolvable_quotient (le_top : wreathMid ≤ ⊤) hsolv]
  exact derivedResidual_wreathMid

private lemma wreathSliceTop_zero : wreathSliceTop 0 = wreathBot := rfl
private lemma wreathSliceTop_one : wreathSliceTop 1 = ⊤ := rfl
private lemma wreathSliceMid_zero : wreathSliceMid 0 = wreathBot := rfl
private lemma wreathSliceMid_one : wreathSliceMid 1 = wreathMid := rfl

/-- In $G = (A_5 \times A_5) \rtimes C_2$, the two $1$-slices `wreathSliceTop` and
`wreathSliceMid` have the same derived residual `(wreathBot, wreathMid)`. -/
theorem sliceDerivedResidual_wreathSliceTop_eq_mid :
    sliceDerivedResidual wreathSliceTop = sliceDerivedResidual wreathSliceMid := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [sliceDerivedResidual_apply, sliceDerivedResidual_apply]
  fin_cases i
  · change derivedResidual (wreathSliceTop 0) = derivedResidual (wreathSliceMid 0)
    rw [wreathSliceTop_zero, wreathSliceMid_zero]
  · change derivedResidual (wreathSliceTop 1) = derivedResidual (wreathSliceMid 1)
    rw [wreathSliceTop_one, wreathSliceMid_one, derivedResidual_top_wreathA5C2,
      derivedResidual_wreathMid]

private lemma sliceDerivedResidual_wreathSliceTop_eq :
    sliceDerivedResidual wreathSliceTop = wreathSliceMid := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [sliceDerivedResidual_apply]
  fin_cases i
  · change derivedResidual (wreathSliceTop 0) = wreathSliceMid 0
    rw [wreathSliceTop_zero, wreathSliceMid_zero]
    exact derivedResidual_wreathBot
  · change derivedResidual (wreathSliceTop 1) = wreathSliceMid 1
    rw [wreathSliceTop_one, wreathSliceMid_one]
    exact derivedResidual_top_wreathA5C2

private lemma base_le_normalizer_inlA5 :
    inlA5 ⊔ inrA5 ≤ Subgroup.normalizer (inlA5 : Set (Equiv.Perm (Fin 5 ⊕ Fin 5))) := by
  refine sup_le Subgroup.le_normalizer ?_
  rintro _ ⟨τ, _, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro a
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have heq : inrPermHom τ * inlPermHom σ * (inrPermHom τ)⁻¹ = inlPermHom σ := by
      rw [← inlPermHom_comm_inrPermHom, mul_assoc, mul_inv_cancel, mul_one]
    rw [heq]
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨σ, hσ, heq⟩
    have ha' : a = (inrPermHom τ)⁻¹ * inlPermHom σ * inrPermHom τ := by
      calc a = (inrPermHom τ)⁻¹ * (inrPermHom τ * a * (inrPermHom τ)⁻¹) * inrPermHom τ := by group
        _ = _ := by rw [heq]
    have hcomm : (inrPermHom τ)⁻¹ * inlPermHom σ * inrPermHom τ = inlPermHom σ := by
      rw [← map_inv, ← inlPermHom_comm_inrPermHom, mul_assoc, ← map_mul, inv_mul_cancel,
        map_one, mul_one]
    rw [ha', hcomm]
    exact ⟨σ, hσ, rfl⟩

/-- In $G = (A_5 \times A_5) \rtimes C_2$, the normalizer of the first factor `wreathBot` is the
index-$2$ subgroup `wreathMid = A_5 \times A_5`. -/
theorem normalizer_wreathBot :
    Subgroup.normalizer (wreathBot : Set ↥wreathA5C2) = wreathMid := by
  have hnorm_mid : wreathMid ≤ Subgroup.normalizer (wreathBot : Set ↥wreathA5C2) := fun y hy ↦
    Subgroup.mem_normalizer_iff.mpr fun x ↦
      Subgroup.mem_normalizer_iff.mp (base_le_normalizer_inlA5 hy) x.1
  refine le_antisymm ?_ hnorm_mid
  intro g hg
  by_contra hnot
  have hsg : swapWG * g ∈ wreathMid := (mem_or_swap_mem_wreathMid g).resolve_left hnot
  have hswap_norm : swapWG ∈ Subgroup.normalizer (wreathBot : Set ↥wreathA5C2) := by
    have heq : swapWG = (swapWG * g) * g⁻¹ := by group
    rw [heq]
    exact (Subgroup.normalizer _).mul_mem (hnorm_mid hsg) ((Subgroup.normalizer _).inv_mem hg)
  let σ₀ : Equiv.Perm (Fin 5) := finRotate 5
  have hσ₀ : σ₀ ∈ alternatingGroup (Fin 5) :=
    Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2)
  let x₀ : ↥wreathA5C2 :=
    ⟨inlPermHom σ₀, Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨σ₀, hσ₀, rfl⟩)⟩
  have hx₀ : x₀ ∈ wreathBot := ⟨σ₀, hσ₀, rfl⟩
  have hconj : swapWG * x₀ * swapWG⁻¹ ∈ wreathBot :=
    (Subgroup.mem_normalizer_iff.mp hswap_norm x₀).mp hx₀
  have hconj' : inrPermHom σ₀ ∈ inlA5 := by
    have heq : (swapWG * x₀ * swapWG⁻¹).1 = inrPermHom σ₀ := by
      change swapPerm * inlPermHom σ₀ * swapPerm⁻¹ = inrPermHom σ₀
      rw [swapPerm_inv, swapPerm_conj_inl]
    rwa [← heq]
  rcases hconj' with ⟨τ, _, hτ⟩
  have h0 := congrArg (fun f : Equiv.Perm (Fin 5 ⊕ Fin 5) ↦ f (Sum.inr 0)) hτ
  have hfix : (inlPermHom τ) (Sum.inr (0 : Fin 5)) = Sum.inr 0 := rfl
  have hrot : (inrPermHom σ₀) (Sum.inr (0 : Fin 5)) = Sum.inr (σ₀ 0) := rfl
  rw [hfix, hrot] at h0
  have hne : σ₀ 0 ≠ 0 := by decide
  exact hne (Sum.inr.inj h0).symm

private lemma sliceDerivedResidual_weylOrbitSlice {n : ℕ} {G : Type u} [Group G] [Finite G]
    (S : Slice n G) (w : SliceWeylGroup S) :
    sliceDerivedResidual (weylOrbitSlice w) = sliceDerivedResidual S := by
  induction w using QuotientGroup.induction_on with | _ r =>
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [sliceDerivedResidual_apply, sliceDerivedResidual_apply, weylOrbitSlice_mk]
  let C : Subgroup G := Subgroup.closure {r.1}
  have hCN : C ≤ Subgroup.normalizer (S i : Set G) :=
    (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ((mem_sliceNormalizer_iff.mp r.2) i))
  let _ : ((S i).subgroupOf C).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hCN
  let _ : ((S i).subgroupOf (C ⊔ S i)).Normal :=
    Subgroup.normal_subgroupOf_sup_of_le_normalizer hCN
  let e : C ⧸ (S i).subgroupOf C ≃* (C ⊔ S i : Subgroup G) ⧸ (S i).subgroupOf (C ⊔ S i) :=
    QuotientGroup.quotientInfEquivProdNormalizerQuotient C (S i) hCN
  have hC_comm : ∀ a b : C, a * b = b * a := fun a b ↦ Subtype.ext <| by
    obtain ⟨ka, hka⟩ := Subgroup.mem_closure_singleton.mp a.2
    obtain ⟨kb, hkb⟩ := Subgroup.mem_closure_singleton.mp b.2
    change a.1 * b.1 = b.1 * a.1
    rw [← hka, ← hkb, ← zpow_add, add_comm, zpow_add]
  have hqC_comm : ∀ x y : C ⧸ (S i).subgroupOf C, x * y = y * x := fun x y ↦ by
    induction x using QuotientGroup.induction_on with | _ a =>
    induction y using QuotientGroup.induction_on with | _ b =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hC_comm a b]
  have hq_comm : ∀ a b : (C ⊔ S i : Subgroup G) ⧸ (S i).subgroupOf (C ⊔ S i), a * b = b * a :=
    fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, hqC_comm])
  have hsolv : Group.IsSolvable ((C ⊔ S i : Subgroup G) ⧸ (S i).subgroupOf (C ⊔ S i)) :=
    Group.isSolvable_of_comm hq_comm
  rw [← derivedResidual_eq_of_normal_isSolvable_quotient le_sup_right hsolv]

private lemma mem_wreathMid_of_isConjSlice_sliceDerivedResidual {T : Slice 1 ↥wreathA5C2}
    (hconj : IsConjSlice (sliceDerivedResidual T) (sliceDerivedResidual wreathSliceTop)) :
    wreathMid ≤ T 1 ∧ ∀ r ∈ sliceNormalizer T, r ∈ wreathMid := by
  obtain ⟨g, hg⟩ := isConjSlice_iff.mp hconj
  rw [← sliceDerivedResidual_smul, sliceDerivedResidual_wreathSliceTop_eq] at hg
  have hg0 : derivedResidual ((g • T) 0) = wreathBot := by
    have h0 := congrArg (fun S' : Slice 1 ↥wreathA5C2 ↦ S' 0) hg
    rwa [sliceDerivedResidual_apply, wreathSliceMid_zero] at h0
  have hg1 : derivedResidual ((g • T) 1) = wreathMid := by
    have h1 := congrArg (fun S' : Slice 1 ↥wreathA5C2 ↦ S' 1) hg
    rwa [sliceDerivedResidual_apply, wreathSliceMid_one] at h1
  have hmid_le_gT1 : wreathMid ≤ (g • T) 1 := by
    rw [← hg1]; exact derivedResidual_le _
  have hmid_le_T1 : wreathMid ≤ T 1 := fun x hx ↦ by
    have hgx : g * x * g⁻¹ ∈ wreathMid := instNormalWreathMid.conj_mem x hx g
    have hmem : g * x * g⁻¹ ∈ (g • T) 1 := hmid_le_gT1 hgx
    rw [smul_slice_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] at hmem
    simpa [mul_assoc] using hmem
  refine ⟨hmid_le_T1, fun r hr ↦ ?_⟩
  have hr0 : MulAut.conj r • T 0 = T 0 := by
    have h0 := (mem_sliceNormalizer_iff.mp hr) 0
    have h0_inv := (Subgroup.normalizer (T 0 : Set ↥wreathA5C2)).inv_mem h0
    rw [Subgroup.mem_normalizer_iff] at h0_inv
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    simpa [mul_assoc] using (h0_inv x).symm
  have hr_res0 : MulAut.conj r • derivedResidual (T 0) = derivedResidual (T 0) := by
    rw [← derivedResidual_conj, hr0]
  have hgr_bot : MulAut.conj (g * r * g⁻¹) • wreathBot = wreathBot := by
    rw [← hg0, smul_slice_apply, derivedResidual_conj, map_mul, map_mul, map_inv,
      mul_smul, mul_smul, inv_smul_smul, hr_res0]
  have hgr_norm : g * r * g⁻¹ ∈ Subgroup.normalizer (wreathBot : Set ↥wreathA5C2) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hmem : g * r * g⁻¹ * x * (g * r * g⁻¹)⁻¹ ∈ MulAut.conj (g * r * g⁻¹) • wreathBot ↔
        x ∈ wreathBot := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      have hid : (g * r * g⁻¹)⁻¹ * ((g * r * g⁻¹) * x * (g * r * g⁻¹)⁻¹) * (g * r * g⁻¹) = x := by
        group
      rw [hid]
    rw [hgr_bot] at hmem
    exact hmem.symm
  rw [normalizer_wreathBot] at hgr_norm
  have hr_mid : g⁻¹ * (g * r * g⁻¹) * g ∈ wreathMid := instNormalWreathMid.conj_mem _ hgr_norm g⁻¹
  simpa [mul_assoc] using hr_mid

private noncomputable def sepGhost : SliceOrbit 1 ↥wreathA5C2 → ℤ := by
  classical
  exact fun o ↦
    if IsConjSlice (sliceDerivedResidual o.out) (sliceDerivedResidual wreathSliceTop) ∧ o.out 1 = ⊤
    then 1 else 0

private lemma sepGhost_weylOrbitSlice (o : SliceOrbit 1 ↥wreathA5C2)
    (w : SliceWeylGroup o.out) : sepGhost (SliceOrbit.mk (weylOrbitSlice w)) = sepGhost o := by
  classical
  let o' := SliceOrbit.mk (weylOrbitSlice w)
  have hconj_out : IsConjSlice o'.out (weylOrbitSlice w) :=
    SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq o')
  have hconj_res :
      IsConjSlice (sliceDerivedResidual o'.out) (sliceDerivedResidual wreathSliceTop) ↔
        IsConjSlice (sliceDerivedResidual o.out) (sliceDerivedResidual wreathSliceTop) := by
    have hres_eq : IsConjSlice (sliceDerivedResidual o'.out) (sliceDerivedResidual o.out) := by
      have h1 := hconj_out.sliceDerivedResidual
      rwa [sliceDerivedResidual_weylOrbitSlice] at h1
    exact ⟨fun h ↦ isConjSlice_trans (isConjSlice_symm hres_eq) h,
      fun h ↦ isConjSlice_trans hres_eq h⟩
  dsimp only [sepGhost]
  change (if IsConjSlice (sliceDerivedResidual o'.out) (sliceDerivedResidual wreathSliceTop) ∧
      o'.out 1 = ⊤ then (1 : ℤ) else 0) =
    if IsConjSlice (sliceDerivedResidual o.out) (sliceDerivedResidual wreathSliceTop) ∧
      o.out 1 = ⊤ then 1 else 0
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    have hres : IsConjSlice (sliceDerivedResidual o.out) (sliceDerivedResidual wreathSliceTop) :=
      hconj_res.mp h1.1
    obtain ⟨hmid, hnorm⟩ := mem_wreathMid_of_isConjSlice_sliceDerivedResidual hres
    have hw1 : weylOrbitSlice w 1 = o.out 1 := by
      induction w using QuotientGroup.induction_on with | _ r =>
      rw [weylOrbitSlice_mk, sup_eq_right, Subgroup.closure_le, Set.singleton_subset_iff]
      exact hmid (hnorm r.1 r.2)
    obtain ⟨g, hg⟩ := isConjSlice_iff.mp hconj_out
    have h1' : MulAut.conj g • o'.out 1 = weylOrbitSlice w 1 :=
      congrArg (fun S' : Slice 1 ↥wreathA5C2 ↦ S' 1) hg
    refine ⟨hres, ?_⟩
    rw [← hw1, ← h1', h1.2]
    ext x
    simp
  · exfalso; apply h1
    have hres' : IsConjSlice (sliceDerivedResidual o'.out) (sliceDerivedResidual wreathSliceTop) :=
      hconj_res.mpr h2.1
    obtain ⟨hmid, hnorm⟩ := mem_wreathMid_of_isConjSlice_sliceDerivedResidual h2.1
    have hw1 : weylOrbitSlice w 1 = o.out 1 := by
      induction w using QuotientGroup.induction_on with | _ r =>
      rw [weylOrbitSlice_mk, sup_eq_right, Subgroup.closure_le, Set.singleton_subset_iff]
      exact hmid (hnorm r.1 r.2)
    obtain ⟨g, hg⟩ := isConjSlice_iff.mp hconj_out
    have h1' : MulAut.conj g • o'.out 1 = o.out 1 := by
      rw [← hw1]; exact congrArg (fun S' : Slice 1 ↥wreathA5C2 ↦ S' 1) hg
    refine ⟨hres', ?_⟩
    rw [h2.2] at h1'
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : MulAut.conj g • x ∈ MulAut.conj g • o'.out 1 := by rw [h1']; trivial
    rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at hx
  · rfl

/-- Existence of an idempotent $e \in B_1((A_5 \times A_5) \rtimes C_2)$ separating
`wreathSliceTop` and `wreathSliceMid` despite having equal derived residuals. -/
theorem exists_idempotent_separating_wreathSlices :
    ∃ e : SimplicialBurnside 1 ↥wreathA5C2,
      IsIdempotentElem e ∧
        simplexMarkRingHom wreathSliceTop e = 1 ∧
        simplexMarkRingHom wreathSliceMid e = 0 := by
  classical
  have hker : sepGhost ∈ LinearMap.ker (obsMapInf 1 ↥wreathA5C2).toIntLinearMap := by
    rw [LinearMap.mem_ker]
    ext o
    change obsMapInf 1 ↥wreathA5C2 sepGhost o = 0
    let _ : Fintype (SliceWeylGroup o.out) := Fintype.ofFinite _
    rw [obsMapInf_apply]
    have hsum :
        (∑ w : SliceWeylGroup o.out,
          (sepGhost (SliceOrbit.mk (weylOrbitSlice w)) :
            ZMod (Nat.card (SliceWeylGroup o.out)))) =
          ∑ _w : SliceWeylGroup o.out,
            (sepGhost o : ZMod (Nat.card (SliceWeylGroup o.out))) :=
      Finset.sum_congr rfl fun w _ ↦ by rw [sepGhost_weylOrbitSlice o w]
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  obtain ⟨e, he⟩ := (exact_ghostMap_obsMapInf (n := 1) (G := ↥wreathA5C2)).2.1.ge hker
  change ghostMap 1 ↥wreathA5C2 e = sepGhost at he
  have he_idem : IsIdempotentElem e := by
    apply ghostMap_injective (n := 1) (G := ↥wreathA5C2)
    rw [map_mul, he]
    ext o
    simp only [Pi.mul_apply, sepGhost]
    split_ifs <;> simp
  have htop_eval : simplexMarkRingHom wreathSliceTop e = 1 := by
    rw [← simplexMarkOrbitRingHom_mk, ← ghostMap_apply, he]
    have hconj : IsConjSlice (SliceOrbit.mk wreathSliceTop).out wreathSliceTop :=
      SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)
    have hres : IsConjSlice (sliceDerivedResidual (SliceOrbit.mk wreathSliceTop).out)
        (sliceDerivedResidual wreathSliceTop) := hconj.sliceDerivedResidual
    have h1 : (SliceOrbit.mk wreathSliceTop).out 1 = ⊤ := by
      obtain ⟨g, hg⟩ := isConjSlice_iff.mp hconj
      have h1' := congrArg (fun S' : Slice 1 ↥wreathA5C2 ↦ S' 1) hg
      change MulAut.conj g • (SliceOrbit.mk wreathSliceTop).out 1 = ⊤ at h1'
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hx : MulAut.conj g • x ∈ MulAut.conj g • (SliceOrbit.mk wreathSliceTop).out 1 := by
        rw [h1']; trivial
      rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at hx
    dsimp only [sepGhost]
    split_ifs with hcond
    · rfl
    · exact absurd ⟨hres, h1⟩ hcond
  have hmid_eval : simplexMarkRingHom wreathSliceMid e = 0 := by
    rw [← simplexMarkOrbitRingHom_mk, ← ghostMap_apply, he]
    have hconj : IsConjSlice (SliceOrbit.mk wreathSliceMid).out wreathSliceMid :=
      SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)
    have h1_ne : (SliceOrbit.mk wreathSliceMid).out 1 ≠ ⊤ := by
      intro htop
      obtain ⟨g, hg⟩ := isConjSlice_iff.mp hconj
      have h1' := congrArg (fun S' : Slice 1 ↥wreathA5C2 ↦ S' 1) hg
      rw [smul_slice_apply, htop] at h1'
      change MulAut.conj g • (⊤ : Subgroup ↥wreathA5C2) = wreathMid at h1'
      have htop' : (⊤ : Subgroup ↥wreathA5C2) = wreathMid := by
        simpa using h1'
      exact swapWG_notMem_wreathMid (htop' ▸ Subgroup.mem_top swapWG)
    dsimp only [sepGhost]
    split_ifs with hcond
    · exact absurd hcond.2 h1_ne
    · rfl
  exact ⟨e, he_idem, htop_eval, hmid_eval⟩

/-- Concrete counterexample to the reverse implication of Proposition 5.6 at $n = 1$ on
$G = (A_5 \times A_5) \rtimes C_2$. -/
theorem prop5_6_reverse_counterexample :
    ∃ (S S' : Slice 1 ↥wreathA5C2),
      IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') ∧
        connectedComponent
            (⟨slicePrimeIdeal S 0, isPrime_slicePrimeIdeal S (.inl rfl)⟩ :
              PrimeSpectrum (SimplicialBurnside 1 ↥wreathA5C2)) ≠
          connectedComponent
            ⟨slicePrimeIdeal S' 0, isPrime_slicePrimeIdeal S' (.inl rfl)⟩ := by
  obtain ⟨e, he_idem, htop, hmid⟩ := exists_idempotent_separating_wreathSlices
  let Ptop : PrimeSpectrum (SimplicialBurnside 1 ↥wreathA5C2) :=
    ⟨slicePrimeIdeal wreathSliceTop 0, isPrime_slicePrimeIdeal wreathSliceTop (.inl rfl)⟩
  let Pmid : PrimeSpectrum (SimplicialBurnside 1 ↥wreathA5C2) :=
    ⟨slicePrimeIdeal wreathSliceMid 0, isPrime_slicePrimeIdeal wreathSliceMid (.inl rfl)⟩
  have hcl : IsClopen (PrimeSpectrum.basicOpen e :
      Set (PrimeSpectrum (SimplicialBurnside 1 ↥wreathA5C2))) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he_idem, rfl⟩
  have hPtop_mem : Ptop ∈ (PrimeSpectrum.basicOpen e :
      Set (PrimeSpectrum (SimplicialBurnside 1 ↥wreathA5C2))) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    change e ∉ slicePrimeIdeal wreathSliceTop 0
    rw [mem_slicePrimeIdeal_iff, htop]
    decide
  have hPmid_not : Pmid ∉ (PrimeSpectrum.basicOpen e :
      Set (PrimeSpectrum (SimplicialBurnside 1 ↥wreathA5C2))) := by
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not]
    change e ∈ slicePrimeIdeal wreathSliceMid 0
    rw [mem_slicePrimeIdeal_iff, hmid]
    rfl
  refine ⟨wreathSliceTop, wreathSliceMid, ?_, fun hcc ↦ hPmid_not ?_⟩
  · rw [sliceDerivedResidual_wreathSliceTop_eq_mid]
    exact isConjSlice_refl _
  · exact hcl.connectedComponent_subset hPtop_mem (hcc ▸ mem_connectedComponent)

/-- Negation of the unguarded reverse implication of Proposition 5.6 for $n = 1$ and $p = p' = 0$.
-/
theorem not_prop5_6_reverse_one_zero :
    ¬ (∀ (G : Type) [Group G] [Finite G] (S S' : Slice 1 G),
        IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') →
          connectedComponent
              (⟨slicePrimeIdeal S 0, isPrime_slicePrimeIdeal S (.inl rfl)⟩ :
                PrimeSpectrum (SimplicialBurnside 1 G)) =
            connectedComponent
              ⟨slicePrimeIdeal S' 0, isPrime_slicePrimeIdeal S' (.inl rfl)⟩) := by
  intro hall
  obtain ⟨S, S', hconj, hne⟩ := prop5_6_reverse_counterexample
  exact hne (hall ↥wreathA5C2 S S' hconj)

/-- Negation of the universal unguarded reverse implication of Proposition 5.6. -/
theorem not_prop5_6_reverse_universal :
    ¬ (∀ (n : ℕ) (G : Type) [Group G] [Finite G] (S S' : Slice n G)
        (p p' : ℕ) (hp : p = 0 ∨ p.Prime) (hp' : p' = 0 ∨ p'.Prime),
        IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') →
          connectedComponent
              (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
                PrimeSpectrum (SimplicialBurnside n G)) =
            connectedComponent
              ⟨slicePrimeIdeal S' p', isPrime_slicePrimeIdeal S' hp'⟩) := by
  intro hall
  obtain ⟨S, S', hconj, hne⟩ := prop5_6_reverse_counterexample
  exact hne (hall 1 ↥wreathA5C2 S S' 0 0 (.inl rfl) (.inl rfl) hconj)

end Prop56ReverseCounterexample

/-! ### Non-vacuity and intended-domain witnesses -/

section DomainWitnesses

private lemma sliceGen_const_bot_ne_one {n : ℕ} {G : Type u} [Group G] [Finite G]
    [Nontrivial G] :
    sliceGen (OrderHom.const (Fin (n + 1)) (⊥ : Subgroup G)) ≠ 1 := by
  intro h1
  have hmark := congrArg (simplexMarkRingHom (⊤ : Slice n G)) h1
  rw [map_one, simplexMarkRingHom_sliceGen] at hmark
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hempty : IsEmpty (invSet (⊤ : Slice n G)
      (quotientSimplex (OrderHom.const (Fin (n + 1)) (⊥ : Subgroup G)))) := ⟨fun ⟨q, hq⟩ ↦ by
    induction q using QuotientGroup.induction_on with | _ a =>
    have hfix := (mem_invSet_iff.mp hq) 0 ⟨g, Subgroup.mem_top g⟩
    rw [quotientSimplex_map_hom_mk] at hfix
    change ((g * a : G) : G ⧸ (⊥ : Subgroup G)) = (a : G ⧸ (⊥ : Subgroup G)) at hfix
    rw [QuotientGroup.eq] at hfix
    have hmem : (g * a)⁻¹ * a ∈ (⊥ : Subgroup G) := hfix
    have heq1 : (g * a)⁻¹ * a = a⁻¹ * g⁻¹ * a := by group
    rw [heq1, Subgroup.mem_bot] at hmem
    have hg1 : g⁻¹ = 1 := by
      calc g⁻¹ = a * (a⁻¹ * g⁻¹ * a) * a⁻¹ := by group
        _ = a * 1 * a⁻¹ := by rw [hmem]
        _ = 1 := by group
    exact hg (inv_eq_one.mp hg1)⟩
  rw [simplexMark_eq_card_invSet, Nat.card_of_isEmpty] at hmark
  exact one_ne_zero hmark.symm

/-- Intended-domain witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$: $S_3$ is finite, solvable,
and non-abelian, $B_0(S_3) \simeq+* A(S_3)$, $\Phi_n^{S_3}$ is injective,
$\dim_{\mathrm{Krull}}(B_n(S_3)) = 1$, and $B_n(S_3)$ is nontrivial with
$\langle \bot \rangle_{S_3} \neq 1$. -/
theorem simplicialBurnside_perm_fin3_witness (n : ℕ) :
    Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
      (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      Nonempty (SimplicialBurnside 0 (Equiv.Perm (Fin 3)) ≃+*
        BurnsideRing (Equiv.Perm (Fin 3))) ∧
      Function.Injective (ghostMap n (Equiv.Perm (Fin 3))) ∧
      ringKrullDim (SimplicialBurnside n (Equiv.Perm (Fin 3))) = 1 ∧
      Nontrivial (SimplicialBurnside n (Equiv.Perm (Fin 3))) ∧
      sliceGen (OrderHom.const (Fin (n + 1)) (⊥ : Subgroup (Equiv.Perm (Fin 3)))) ≠ 1 :=
  ⟨Equiv.Perm.isSolvable (by simp),
    by decide,
    ⟨simplicialBurnsideZeroRingEquiv⟩,
    ghostMap_injective,
    ringKrullDim_simplicialBurnside_eq_one,
    inferInstance,
    sliceGen_const_bot_ne_one⟩

/-- The finite simple group $A_5 = \mathrm{alternatingGroup}(\mathrm{Fin}\, 5)$ is not solvable.
-/
theorem not_isSolvable_alternatingGroup_five : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have htop_solv : Group.IsSolvable (⊤ : Subgroup (alternatingGroup (Fin 5))) :=
    Group.isSolvable_of_isSolvable_injective
      (⊤ : Subgroup (alternatingGroup (Fin 5))).subtype_injective
  have hbot : derivedResidual (⊤ : Subgroup (alternatingGroup (Fin 5))) = ⊥ :=
    (derivedResidual_eq_bot_iff_isSolvable _).mpr htop_solv
  have hperf : derivedResidual (⊤ : Subgroup (alternatingGroup (Fin 5))) = ⊤ := by
    refine derivedResidual_eq_self_of_perfect _ ?_
    rw [← commutator_def]
    exact commutator_alternatingGroup_eq_top (by simp)
  have hbt : (⊥ : Subgroup (alternatingGroup (Fin 5))) = ⊤ := hbot.symm.trans hperf
  let g : alternatingGroup (Fin 5) :=
    ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2)⟩
  have hmem : g ∈ (⊥ : Subgroup (alternatingGroup (Fin 5))) := hbt ▸ Subgroup.mem_top g
  rw [Subgroup.mem_bot] at hmem
  have h0 := congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) hmem
  have hne : finRotate 5 0 ≠ 0 := by decide
  exact hne h0

/-- Intended-domain witness on $A_5 = \mathrm{alternatingGroup}(\mathrm{Fin}\, 5)$: $A_5$ is
finite, simple, and nonsolvable, while $B_n(A_5)$ is nontrivial of Krull dimension $1$ with
injective ghost map and $\langle \bot \rangle_{A_5} \neq 1$. -/
theorem alternatingGroup_five_witness (n : ℕ) :
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) ∧
      Function.Injective (ghostMap n (alternatingGroup (Fin 5))) ∧
      ringKrullDim (SimplicialBurnside n (alternatingGroup (Fin 5))) = 1 ∧
      Nontrivial (SimplicialBurnside n (alternatingGroup (Fin 5))) ∧
      sliceGen (OrderHom.const (Fin (n + 1)) (⊥ : Subgroup (alternatingGroup (Fin 5)))) ≠ 1 :=
  ⟨alternatingGroup.isSimpleGroup (by simp),
    not_isSolvable_alternatingGroup_five,
    ghostMap_injective,
    ringKrullDim_simplicialBurnside_eq_one,
    inferInstance,
    sliceGen_const_bot_ne_one⟩

/-- The wreath product $(A_5 \times A_5) \rtimes C_2$ (`wreathA5C2`) is not solvable. -/
theorem not_isSolvable_wreathA5C2 : ¬ Group.IsSolvable ↥wreathA5C2 := by
  intro hsolv
  have hbot_solv : Group.IsSolvable wreathBot :=
    Group.isSolvable_of_isSolvable_injective wreathBot.subtype_injective
  have hbot : derivedResidual wreathBot = ⊥ :=
    (derivedResidual_eq_bot_iff_isSolvable wreathBot).mpr hbot_solv
  rw [derivedResidual_wreathBot] at hbot
  let x₀ : ↥wreathA5C2 :=
    ⟨inlPermHom (finRotate 5), Subgroup.mem_sup_left (Subgroup.mem_sup_left
      ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2), rfl⟩)⟩
  have hx₀ : x₀ ∈ wreathBot :=
    ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2), rfl⟩
  rw [hbot, Subgroup.mem_bot] at hx₀
  have h0 := congrArg (fun x : ↥wreathA5C2 ↦ x.1 (Sum.inl 0)) hx₀
  have hne : finRotate 5 0 ≠ 0 := by decide
  exact hne (Sum.inl.inj h0)

end DomainWitnesses

end Papers.arxiv_2109_12620
