module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Papers.arxiv_2109_12620.Decomposition

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The $n$-Simplicial Burnside Group $B_n(G)$ and Simplicial Operators

This module formalizes Section 2 (lines 475–510) of Ibrahima Tounkara, *Simplicial Burnside ring*
(`arXiv:2109.12620`), under standard Lean axioms:

- The Grothendieck group $B_n(G) = \Omega_n(G) / \tilde{\Omega}_n(G)$ (`SimplicialBurnside n G`),
  its quotient map `pi`, slice generators `sliceGen` and `sliceOrbitGen`, and the unamended
  proper quotient `ProperSimplicialBurnside n G` (Definition 2.11).
- Universal property `liftAddMonoidHom`, mark homomorphisms `simplexMarkAddHom`, and nontriviality
  `Nontrivial (SimplicialBurnside n G)` (Remark 2.12).
- Face homomorphisms `faceHom j` ($j \in \{1, \dots, n+1\}$ via `faceFunctor j.succ`) and
  degeneracy homomorphisms `degeneracyHom i` ($i \in \{0, \dots, n\}$) satisfying the simplicial
  identities on $B_\bullet(G)$ (Proposition 2.13).

## Main declarations

- `Papers.arxiv_2109_12620.SimplicialBurnside`,
  `Papers.arxiv_2109_12620.ProperSimplicialBurnside`, `Papers.arxiv_2109_12620.pi`,
  `Papers.arxiv_2109_12620.sliceGen`, `Papers.arxiv_2109_12620.sliceOrbitGen`:
  the $n$-simplicial Burnside group and generators.
- `Papers.arxiv_2109_12620.liftAddMonoidHom`, `Papers.arxiv_2109_12620.simplexMarkAddHom`,
  `Papers.arxiv_2109_12620.instNontrivialSimplicialBurnside`: universal property, marks, and
  nontriviality.
- `Papers.arxiv_2109_12620.faceHom`, `Papers.arxiv_2109_12620.degeneracyHom`: induced face
  and degeneracy homomorphisms and their simplicial identities.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 2,
  L475–521):
  - Definition 2.11 (L475–481): `simplicialIsoSetoid`, `SimplicialIsoClass`, `SimplicialOmega`,
    `decompSubgroup`, `properDecompSubgroup`, `SimplicialBurnside`, `ProperSimplicialBurnside`.
  - Remark 2.12 `` (L487–495): `liftAddMonoidHom`, `simplexMarkAddHom`,
    `instNontrivialSimplicialBurnside`.
  - Proposition 2.13 `` (L499–510): `faceHom`, `degeneracyHom`, and the
    simplicial identities `faceHom_comp_faceHom`, `degeneracyHom_comp_degeneracyHom`,
    `faceHom_comp_degeneracyHom_of_lt`, `faceHom_comp_degeneracyHom_self`,
    `faceHom_comp_degeneracyHom_succ`, `faceHom_comp_degeneracyHom_of_gt`.
  - Notation (L512–515): `pi`, `sliceGen`, `sliceOrbitGen`.

## Formalization Notes

- Definition 2.11 (L475–481): requiring non-empty summands prevents $\emptyset_n$ from occurring
  in $\tilde{\Omega}_n(G)$, leaving $\pi(\emptyset_n) \neq 0$ in `ProperSimplicialBurnside`. We
  define `SimplicialBurnside` using `IsDecompTriple` and retain `ProperSimplicialBurnside` for
  comparison.
- Proposition 2.13 `` (L499–502): the face functor $d_0$ does not respect
  $0$-decompositions and does not descend to $B_n(G) \to B_{n-1}(G)$; `faceHom j` is defined
  for `j : Fin (n + 1)` via `faceFunctor j.succ` ($j = 1, \dots, n+1$).
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory

universe u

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

end Helpers

/-! ### Definition 2.11: The $n$-simplicial Burnside group $B_n(G)$ -/

section BurnsideGroup

/-- Isomorphism equivalence relation on $(n, G)$-simplices. -/
def simplicialIsoSetoid (n : ℕ) (G : Type u) [Group G] : Setoid (SimplicialGSet n G) where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X ↦ ⟨Iso.refl X⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

lemma simplicialIsoSetoid_def (n : ℕ) (G : Type u) [Group G] :
    simplicialIsoSetoid n G = ⟨fun X Y ↦ Nonempty (X ≅ Y),
      ⟨fun X ↦ ⟨Iso.refl X⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩ := by rfl

@[simp] lemma simplicialIsoSetoid_iff {n : ℕ} {G : Type u} [Group G]
    {X Y : SimplicialGSet n G} : (simplicialIsoSetoid n G).r X Y ↔ Nonempty (X ≅ Y) := by rfl

/-- Type of isomorphism classes of $(n, G)$-simplices. -/
@[expose] def SimplicialIsoClass (n : ℕ) (G : Type u) [Group G] : Type (u + 1) :=
  Quotient (simplicialIsoSetoid n G)

/-- Canonical projection from $(n, G)$-simplices to isomorphism classes. -/
@[expose] def SimplicialIsoClass.mk {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G) :
    SimplicialIsoClass n G := Quotient.mk (simplicialIsoSetoid n G) X

lemma SimplicialIsoClass.mk_def {n : ℕ} {G : Type u} [Group G] (X : SimplicialGSet n G) :
    SimplicialIsoClass.mk X = Quotient.mk (simplicialIsoSetoid n G) X := by rfl

lemma SimplicialIsoClass.ind {n : ℕ} {G : Type u} [Group G]
    {motive : SimplicialIsoClass n G → Prop}
    (h : ∀ X : SimplicialGSet n G, motive (SimplicialIsoClass.mk X))
    (c : SimplicialIsoClass n G) : motive c := Quotient.ind h c

@[simp] lemma SimplicialIsoClass.mk_eq_mk_iff {n : ℕ} {G : Type u} [Group G]
    {X Y : SimplicialGSet n G} :
    SimplicialIsoClass.mk X = SimplicialIsoClass.mk Y ↔ Nonempty (X ≅ Y) := Quotient.eq

/-- Lifting a map invariant under isomorphisms to `SimplicialIsoClass n G`. -/
def SimplicialIsoClass.lift {n : ℕ} {G : Type u} [Group G] {M : Type*}
    (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (c : SimplicialIsoClass n G) : M := Quotient.lift φ (fun _ _ h ↦ hiso h) c

@[simp] lemma SimplicialIsoClass.lift_mk {n : ℕ} {G : Type u} [Group G] {M : Type*}
    (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (X : SimplicialGSet n G) :
    SimplicialIsoClass.lift φ hiso (SimplicialIsoClass.mk X) = φ X := by rfl

/-- The free abelian group $\Omega_n(G)$ on isomorphism classes of $(n, G)$-simplices. -/
abbrev SimplicialOmega (n : ℕ) (G : Type u) [Group G] : Type (u + 1) :=
  FreeAbelianGroup (SimplicialIsoClass n G)

/-- Subgroup $\tilde{\Omega}_n(G) \le \Omega_n(G)$ generated by `[X] - [A] - [B]`. -/
def decompSubgroup (n : ℕ) (G : Type u) [Group G] : AddSubgroup (SimplicialOmega n G) :=
  AddSubgroup.closure
    { z | ∃ X A B : SimplicialGSet n G, IsDecompTriple X A B ∧
      z = FreeAbelianGroup.of (SimplicialIsoClass.mk X) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk A) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk B) }

lemma decompSubgroup_def (n : ℕ) (G : Type u) [Group G] :
    decompSubgroup n G = AddSubgroup.closure
      { z | ∃ X A B : SimplicialGSet n G, IsDecompTriple X A B ∧
        z = FreeAbelianGroup.of (SimplicialIsoClass.mk X) -
          FreeAbelianGroup.of (SimplicialIsoClass.mk A) -
          FreeAbelianGroup.of (SimplicialIsoClass.mk B) } := by rfl

/-- Unamended proper decomposition subgroup generated by triples with `S.Nonempty ∧ T.Nonempty`. -/
def properDecompSubgroup (n : ℕ) (G : Type u) [Group G] : AddSubgroup (SimplicialOmega n G) :=
  AddSubgroup.closure
    { z | ∃ X A B : SimplicialGSet n G, IsProperDecompTriple X A B ∧
      z = FreeAbelianGroup.of (SimplicialIsoClass.mk X) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk A) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk B) }

lemma properDecompSubgroup_def (n : ℕ) (G : Type u) [Group G] :
    properDecompSubgroup n G = AddSubgroup.closure
      { z | ∃ X A B : SimplicialGSet n G, IsProperDecompTriple X A B ∧
        z = FreeAbelianGroup.of (SimplicialIsoClass.mk X) -
          FreeAbelianGroup.of (SimplicialIsoClass.mk A) -
          FreeAbelianGroup.of (SimplicialIsoClass.mk B) } := by rfl

lemma properDecompSubgroup_le_decompSubgroup (n : ℕ) (G : Type u) [Group G] :
    properDecompSubgroup n G ≤ decompSubgroup n G :=
  AddSubgroup.closure_mono fun _ ⟨X, A, B, h, hz⟩ ↦ ⟨X, A, B, h.toDecompTriple, hz⟩

/-- The $n$-simplicial Burnside group $B_n(G) = \Omega_n(G) / \tilde{\Omega}_n(G)$. -/
@[expose] def SimplicialBurnside (n : ℕ) (G : Type u) [Group G] : Type (u + 1) :=
  SimplicialOmega n G ⧸ decompSubgroup n G

/-- The unamended proper-decomposition quotient $\Omega_n(G) / \tilde{\Omega}^{\mathrm{prop}}_n(G)$
defined using non-empty summands only. -/
@[expose] def ProperSimplicialBurnside (n : ℕ) (G : Type u) [Group G] : Type (u + 1) :=
  SimplicialOmega n G ⧸ properDecompSubgroup n G

noncomputable instance instAddCommGroupSimplicialBurnside (n : ℕ) (G : Type u) [Group G] :
    AddCommGroup (SimplicialBurnside n G) :=
  inferInstanceAs (AddCommGroup (SimplicialOmega n G ⧸ decompSubgroup n G))

noncomputable instance instAddCommGroupProperSimplicialBurnside (n : ℕ) (G : Type u) [Group G] :
    AddCommGroup (ProperSimplicialBurnside n G) :=
  inferInstanceAs (AddCommGroup (SimplicialOmega n G ⧸ properDecompSubgroup n G))

end BurnsideGroup

section BurnsideMaps

variable {n : ℕ} {G : Type u} [Group G]

/-- Quotient class map $\pi : \mathcal{C}_n^G \to B_n(G)$. -/
noncomputable def pi (X : SimplicialGSet n G) : SimplicialBurnside n G :=
  QuotientAddGroup.mk' (decompSubgroup n G) (FreeAbelianGroup.of (SimplicialIsoClass.mk X))

lemma pi_def (X : SimplicialGSet n G) :
    pi X = QuotientAddGroup.mk' (decompSubgroup n G)
      (FreeAbelianGroup.of (SimplicialIsoClass.mk X)) := by rfl

lemma pi_of_iso {X Y : SimplicialGSet n G} (h : Nonempty (X ≅ Y)) : pi X = pi Y := by
  rw [pi_def, pi_def, SimplicialIsoClass.mk_eq_mk_iff.mpr h]

lemma pi_congr {X Y : SimplicialGSet n G} (e : X ≅ Y) : pi X = pi Y := pi_of_iso ⟨e⟩

lemma pi_eq_add_of_isDecompTriple {X A B : SimplicialGSet n G} (h : IsDecompTriple X A B) :
    pi X = pi A + pi B := by
  have hq : QuotientAddGroup.mk' (decompSubgroup n G)
      (FreeAbelianGroup.of (SimplicialIsoClass.mk X) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk A) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk B)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨X, A, B, h, rfl⟩)
  rw [map_sub, map_sub] at hq
  change pi X - pi A - pi B = 0 at hq
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub, hq])

@[simp] lemma pi_coprodSimplex (A B : SimplicialGSet n G) :
    pi (coprodSimplex A B) = pi A + pi B :=
  pi_eq_add_of_isDecompTriple (isDecompTriple_coprodSimplex A B)

theorem SimplicialBurnside.induction_on {motive : SimplicialBurnside n G → Prop}
    (x : SimplicialBurnside n G) (zero : motive 0)
    (pi_mem : ∀ X : SimplicialGSet n G, motive (pi X))
    (neg : ∀ a : SimplicialBurnside n G, motive a → motive (-a))
    (add : ∀ a b : SimplicialBurnside n G, motive a → motive b → motive (a + b)) :
    motive x := by
  induction x using QuotientAddGroup.induction_on with | _ z =>
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact zero
  | of c => induction c using SimplicialIsoClass.ind with | _ X => exact pi_mem X
  | neg _ ha => exact neg _ ha
  | add _ _ ha hb => exact add _ _ ha hb

theorem ext_pi {M : Type*} [AddCommGroup M] {f g : SimplicialBurnside n G →+ M}
    (h : ∀ X : SimplicialGSet n G, f (pi X) = g (pi X)) : f = g := by
  ext x; induction x using SimplicialBurnside.induction_on with
  | zero => simp | pi_mem X => exact h X | neg _ ha => simp [ha]
  | add _ _ ha hb => simp [ha, hb]

theorem closure_range_pi_eq_top :
    AddSubgroup.closure (Set.range (pi (n := n) (G := G))) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']; intro x
  induction x using SimplicialBurnside.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | pi_mem X => exact AddSubgroup.subset_closure ⟨X, rfl⟩
  | neg _ ha => exact AddSubgroup.neg_mem _ ha
  | add _ _ ha hb => exact AddSubgroup.add_mem _ ha hb

/-- Quotient class map $\pi^{\mathrm{prop}} : \mathcal{C}_n^G \to B_n^{\mathrm{prop}}(G)$. -/
noncomputable def properPi (X : SimplicialGSet n G) : ProperSimplicialBurnside n G :=
  QuotientAddGroup.mk' (properDecompSubgroup n G) (FreeAbelianGroup.of (SimplicialIsoClass.mk X))

lemma properPi_def (X : SimplicialGSet n G) :
    properPi X = QuotientAddGroup.mk' (properDecompSubgroup n G)
      (FreeAbelianGroup.of (SimplicialIsoClass.mk X)) := by rfl

lemma properPi_of_iso {X Y : SimplicialGSet n G} (h : Nonempty (X ≅ Y)) :
    properPi X = properPi Y := by
  rw [properPi_def, properPi_def, SimplicialIsoClass.mk_eq_mk_iff.mpr h]

lemma properPi_eq_add_of_isProperDecompTriple {X A B : SimplicialGSet n G}
    (h : IsProperDecompTriple X A B) : properPi X = properPi A + properPi B := by
  have hq : QuotientAddGroup.mk' (properDecompSubgroup n G)
      (FreeAbelianGroup.of (SimplicialIsoClass.mk X) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk A) -
        FreeAbelianGroup.of (SimplicialIsoClass.mk B)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨X, A, B, h, rfl⟩)
  rw [map_sub, map_sub] at hq
  change properPi X - properPi A - properPi B = 0 at hq
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub, hq])

/-- Canonical quotient homomorphism `ProperSimplicialBurnside n G →+ SimplicialBurnside n G`. -/
noncomputable def properToSimplicialBurnside :
    ProperSimplicialBurnside n G →+ SimplicialBurnside n G :=
  QuotientAddGroup.map (properDecompSubgroup n G) (decompSubgroup n G) (AddMonoidHom.id _)
    (fun _ hx ↦ by simpa using properDecompSubgroup_le_decompSubgroup n G hx)

@[simp] lemma properToSimplicialBurnside_properPi (X : SimplicialGSet n G) :
    properToSimplicialBurnside (properPi X) = pi X := by rfl

/-- Universal property of `ProperSimplicialBurnside n G`. -/
noncomputable def properLiftAddMonoidHom {M : Type*} [AddCommGroup M]
    (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ {X A B : SimplicialGSet n G}, IsProperDecompTriple X A B → φ X = φ A + φ B) :
    ProperSimplicialBurnside n G →+ M :=
  QuotientAddGroup.lift (properDecompSubgroup n G)
    (FreeAbelianGroup.lift (SimplicialIsoClass.lift φ hiso)) fun z hz ↦ by
      change z ∈ (FreeAbelianGroup.lift (SimplicialIsoClass.lift φ hiso)).ker
      refine (AddSubgroup.closure_le _).mpr ?_ hz
      rintro _ ⟨X, A, B, htri, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
        SimplicialIsoClass.lift_mk, hadd htri]
      abel

@[simp] lemma properLiftAddMonoidHom_properPi {M : Type*} [AddCommGroup M]
    (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ {X A B : SimplicialGSet n G}, IsProperDecompTriple X A B → φ X = φ A + φ B)
    (X : SimplicialGSet n G) : properLiftAddMonoidHom φ hiso hadd (properPi X) = φ X := by
  change FreeAbelianGroup.lift (SimplicialIsoClass.lift φ hiso)
    (FreeAbelianGroup.of (SimplicialIsoClass.mk X)) = φ X
  rw [FreeAbelianGroup.lift_apply_of, SimplicialIsoClass.lift_mk]

/-- Universal property of `SimplicialBurnside n G` (Remark 2.12). -/
noncomputable def liftAddMonoidHom {M : Type*} [AddCommGroup M] (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ {X A B : SimplicialGSet n G}, IsDecompTriple X A B → φ X = φ A + φ B) :
    SimplicialBurnside n G →+ M :=
  QuotientAddGroup.lift (decompSubgroup n G)
    (FreeAbelianGroup.lift (SimplicialIsoClass.lift φ hiso)) fun z hz ↦ by
      change z ∈ (FreeAbelianGroup.lift (SimplicialIsoClass.lift φ hiso)).ker
      refine (AddSubgroup.closure_le _).mpr ?_ hz
      rintro _ ⟨X, A, B, htri, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
        SimplicialIsoClass.lift_mk, hadd htri]
      abel

@[simp] lemma liftAddMonoidHom_pi {M : Type*} [AddCommGroup M] (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ {X A B : SimplicialGSet n G}, IsDecompTriple X A B → φ X = φ A + φ B)
    (X : SimplicialGSet n G) : liftAddMonoidHom φ hiso hadd (pi X) = φ X := by
  change FreeAbelianGroup.lift (SimplicialIsoClass.lift φ hiso)
    (FreeAbelianGroup.of (SimplicialIsoClass.mk X)) = φ X
  rw [FreeAbelianGroup.lift_apply_of, SimplicialIsoClass.lift_mk]

theorem liftAddMonoidHom_unique {M : Type*} [AddCommGroup M] (φ : SimplicialGSet n G → M)
    (hiso : ∀ {X Y : SimplicialGSet n G}, Nonempty (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ {X A B : SimplicialGSet n G}, IsDecompTriple X A B → φ X = φ A + φ B)
    (f : SimplicialBurnside n G →+ M) (hf : ∀ X : SimplicialGSet n G, f (pi X) = φ X) :
    f = liftAddMonoidHom φ hiso hadd :=
  ext_pi fun X ↦ (hf X).trans (liftAddMonoidHom_pi φ hiso hadd X).symm

end BurnsideMaps

/-! ### Slice generators, mark homomorphisms, and nontriviality -/

section GeneratorsAndMarks

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Generator $\langle \bar{\mathcal{S}} \rangle_G := \pi((G / \bar{\mathcal{S}})_n) \in B_n(G)$. -/
noncomputable def sliceGen (S : Slice n G) : SimplicialBurnside n G := pi (quotientSimplex S)

lemma sliceGen_def (S : Slice n G) : sliceGen S = pi (quotientSimplex S) := by rfl

@[simp] lemma sliceGen_smul (g : G) (S : Slice n G) : sliceGen (g • S) = sliceGen S :=
  pi_of_iso ⟨(quotientSimplexIsoOfSmul g S).symm⟩

lemma sliceGen_eq_of_isConjSlice {S T : Slice n G} (h : IsConjSlice S T) :
    sliceGen S = sliceGen T :=
  pi_of_iso (nonempty_iso_quotientSimplex_iff.mpr h)

/-- Generator $\langle o \rangle_G \in B_n(G)$ associated to $o \in [\Pi_n(G)]$. -/
noncomputable def sliceOrbitGen (o : SliceOrbit n G) : SimplicialBurnside n G :=
  Quotient.lift (sliceGen (n := n) (G := G))
    (fun _ _ h ↦ sliceGen_eq_of_isConjSlice (SliceOrbit.mk_eq_mk_iff.mp (Quotient.sound h))) o

lemma sliceOrbitGen_def (o : SliceOrbit n G) :
    sliceOrbitGen o = Quotient.lift (sliceGen (n := n) (G := G))
      (fun _ _ h ↦ sliceGen_eq_of_isConjSlice (SliceOrbit.mk_eq_mk_iff.mp (Quotient.sound h))) o :=
  by rfl

@[simp] lemma sliceOrbitGen_mk (S : Slice n G) :
    sliceOrbitGen (SliceOrbit.mk S) = sliceGen S := by rfl

/-- Mark homomorphism $\phi_{\bar{\mathcal{S}}} : B_n(G) \to \mathbb{Z}$. -/
noncomputable def simplexMarkAddHom (S : Slice n G) : SimplicialBurnside n G →+ ℤ :=
  liftAddMonoidHom (fun X ↦ (simplexMark S X : ℤ))
    (fun ⟨e⟩ ↦ congrArg Nat.cast (simplexMark_of_iso S e))
    (fun h ↦ by exact_mod_cast simplexMark_eq_add_of_isDecompTriple S h)

lemma simplexMarkAddHom_def (S : Slice n G) :
    simplexMarkAddHom S = liftAddMonoidHom (fun X ↦ (simplexMark S X : ℤ))
      (fun ⟨e⟩ ↦ congrArg Nat.cast (simplexMark_of_iso S e))
      (fun h ↦ by exact_mod_cast simplexMark_eq_add_of_isDecompTriple S h) := by rfl

@[simp] lemma simplexMarkAddHom_pi (S : Slice n G) (X : SimplicialGSet n G) :
    simplexMarkAddHom S (pi X) = (simplexMark S X : ℤ) := by
  rw [simplexMarkAddHom_def, liftAddMonoidHom_pi]

@[simp] lemma simplexMarkAddHom_sliceGen (S T : Slice n G) :
    simplexMarkAddHom S (sliceGen T) = (simplexMark S (quotientSimplex T) : ℤ) :=
  simplexMarkAddHom_pi S (quotientSimplex T)

@[simp] lemma simplexMarkAddHom_smul (g : G) (S : Slice n G) :
    simplexMarkAddHom (g • S) = simplexMarkAddHom S := ext_pi fun _ ↦ by simp

lemma simplexMarkAddHom_eq_of_isConjSlice {S T : Slice n G} (h : IsConjSlice S T) :
    simplexMarkAddHom S = simplexMarkAddHom T := by
  rcases isConjSlice_iff.mp h with ⟨g, rfl⟩; exact (simplexMarkAddHom_smul g S).symm

/-- Remark 2.12: $B_n(G)$ is nontrivial for every finite group $G$. -/
instance instNontrivialSimplicialBurnside : Nontrivial (SimplicialBurnside n G) := by
  refine ⟨⟨sliceGen (⊤ : Slice n G), 0, fun h ↦ ?_⟩⟩
  have hmark : simplexMarkAddHom (⊤ : Slice n G) (sliceGen (⊤ : Slice n G)) = 0 := by
    rw [h, map_zero]
  rw [simplexMarkAddHom_sliceGen] at hmark
  have hfin : Finite (quotientSimplex (⊤ : Slice n G) ⟶ quotientSimplex (⊤ : Slice n G)) :=
    Finite.of_equiv _ (homQuotientSimplexEquivInvSet (⊤ : Slice n G)
      (quotientSimplex (⊤ : Slice n G))).symm
  have hne : Nonempty (quotientSimplex (⊤ : Slice n G) ⟶ quotientSimplex (⊤ : Slice n G)) :=
    ⟨𝟙 _⟩
  have hpos : 0 < simplexMark (⊤ : Slice n G) (quotientSimplex (⊤ : Slice n G)) := by
    rw [simplexMark_def]; exact @Nat.card_pos _ hne hfin
  omega

end GeneratorsAndMarks

/-! ### Proposition 2.13: Face and degeneracy homomorphisms -/

section SimplicialHomomorphisms

variable {n : ℕ} {G : Type u} [Group G]

private lemma precomp_preserves_pullback {m r : ℕ} (φ : Fin (m + 1) →o Fin (r + 1))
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

private lemma preimage_smul_closed {r : ℕ} {X : SimplicialGSet r G} {i j : Fin (r + 1)}
    (h : i ≤ j) {S : Set (X.obj j).V} (hS : ∀ g : G, ∀ x ∈ S, g • x ∈ S) :
    ∀ g : G, ∀ x ∈ (X.map (homOfLE h)).hom ⁻¹' S, g • x ∈ (X.map (homOfLE h)).hom ⁻¹' S :=
  fun g x hx ↦ by
    change (X.map (homOfLE h)).hom (g • x) ∈ S; rw [action_hom_smul]; exact hS g _ hx

/-- The face functor $d_{j+1}$ (`faceFunctor j.succ`) preserves decomposition triples $\Gamma$. -/
theorem IsDecompTriple.face_succ (j : Fin (n + 1)) {X A B : SimplicialGSet (n + 1) G}
    (h : IsDecompTriple X A B) :
    IsDecompTriple ((faceFunctor j.succ).obj X) ((faceFunctor j.succ).obj A)
      ((faceFunctor j.succ).obj B) := by
  rcases isDecompTriple_iff.mp h with ⟨k, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  have hex : ∃ (k' : Fin (n + 1)) (hle : j.succ.succAbove k' ≤ k),
      ∀ t : Fin (n + 1), t ≤ k' ↔ j.succ.succAbove t ≤ k := by
    rcases lt_trichotomy k j.succ with hlt | rfl | hgt
    · have hcast : (⟨k.1, by omega⟩ : Fin (n + 1)).castSucc < j.succ := hlt
      have heq : j.succ.succAbove ⟨k.1, by omega⟩ = k := Fin.succAbove_of_castSucc_lt _ _ hcast
      exact ⟨⟨k.1, by omega⟩, heq.le, fun t ↦ by
        conv_rhs => rw [← heq]
        exact Fin.succAbove_le_succAbove_iff.symm⟩
    · refine ⟨j, (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ).trans_le
        Fin.castSucc_lt_succ.le, fun t ↦ ?_⟩
      by_cases hm : t ≤ j
      · have hlt' : t.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hm
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; exact ⟨fun _ ↦ hlt'.le, fun _ ↦ hm⟩
      · have hle' : j.succ ≤ t.castSucc :=
          Fin.mk_le_mk.mpr (by have h' : j.1 < t.1 := not_le.mp hm; change j.1 + 1 ≤ t.1; omega)
        rw [Fin.succAbove_of_le_castSucc _ _ hle']
        exact ⟨fun h1 ↦ (hm h1).elim, fun h2 ↦
          (not_le_of_gt (lt_of_le_of_lt hle' Fin.castSucc_lt_succ) h2).elim⟩
    · have hgt1 : j.1 + 1 < k.1 := hgt
      have hle' : j.succ ≤ (⟨k.1 - 1, by omega⟩ : Fin (n + 1)).castSucc :=
        Fin.mk_le_mk.mpr (by change j.1 + 1 ≤ k.1 - 1; omega)
      have heq : j.succ.succAbove ⟨k.1 - 1, by omega⟩ = k := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle']; exact Fin.ext (by dsimp; omega)
      exact ⟨⟨k.1 - 1, by omega⟩, heq.le, fun t ↦ by
        conv_rhs => rw [← heq]
        exact Fin.succAbove_le_succAbove_iff.symm⟩
  rcases hex with ⟨k', hle, hiff⟩
  let φ := (Fin.succAboveOrderEmb j.succ).toOrderHom
  have hS' := preimage_smul_closed hle hS; have hT' := preimage_smul_closed hle hT
  obtain ⟨ePA⟩ := precomp_preserves_pullback φ hle hiff S hS hS'
  obtain ⟨ePB⟩ := precomp_preserves_pullback φ hle hiff T hT hT'
  exact isDecompTriple_iff.mpr ⟨k', _, _, isDecompAt_iff.mpr ⟨hS', hT',
    isCompl_preimage (X.map (homOfLE hle)).hom hc,
    ⟨((faceFunctor j.succ).mapIso eA).trans ePA⟩,
    ⟨((faceFunctor j.succ).mapIso eB).trans ePB⟩⟩⟩

/-- The degeneracy functor $s_i$ (`degeneracyFunctor i`) preserves decomposition triples
$\Gamma$. -/
theorem IsDecompTriple.degeneracy (i : Fin (n + 1)) {X A B : SimplicialGSet n G}
    (h : IsDecompTriple X A B) :
    IsDecompTriple ((degeneracyFunctor i).obj X) ((degeneracyFunctor i).obj A)
      ((degeneracyFunctor i).obj B) := by
  rcases isDecompTriple_iff.mp h with ⟨k, S, T, hAt⟩
  rcases isDecompAt_iff.mp hAt with ⟨hS, hT, hc, ⟨eA⟩, ⟨eB⟩⟩
  have hex : ∃ (k' : Fin (n + 2)) (hle : i.predAbove k' ≤ k),
      ∀ t : Fin (n + 2), t ≤ k' ↔ i.predAbove t ≤ k := by
    by_cases hki : k < i
    · refine ⟨k.castSucc, ?_, fun t ↦ ?_⟩
      · rw [Fin.predAbove_of_le_castSucc _ _ hki.le]; exact Fin.mk_le_mk.mpr le_rfl
      · by_cases ht : t ≤ k.castSucc
        · rw [Fin.predAbove_of_le_castSucc _ _ (ht.trans hki.le)]; exact ⟨fun _ ↦ ht, fun _ ↦ ht⟩
        · refine ⟨fun h1 ↦ (ht h1).elim, fun h2 ↦ ?_⟩
          by_cases hti : t ≤ i.castSucc
          · rw [Fin.predAbove_of_le_castSucc _ _ hti] at h2; exact (ht h2).elim
          · rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.mp hti)] at h2
            have hlt : i.1 < t.1 := not_le.mp hti
            have hki' : k.1 < i.1 := hki; have h2' : t.1 - 1 ≤ k.1 := h2; omega
    · have hik : i ≤ k := not_lt.mp hki
      have hlt : i.castSucc < k.succ :=
        lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hik) Fin.castSucc_lt_succ
      refine ⟨k.succ, ?_, fun t ↦ ?_⟩
      · rw [Fin.predAbove_of_castSucc_lt _ _ hlt]; exact Fin.mk_le_mk.mpr le_rfl
      · by_cases ht : t ≤ k.succ
        · refine ⟨fun _ ↦ ?_, fun _ ↦ ht⟩
          by_cases hti : t ≤ i.castSucc
          · rw [Fin.predAbove_of_le_castSucc _ _ hti]
            exact Fin.mk_le_mk.mpr (Nat.le_trans hti hik)
          · rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.mp hti)]
            have ht' : t.1 ≤ k.1 + 1 := ht
            exact Fin.mk_le_mk.mpr (by change t.1 - 1 ≤ k.1; omega)
        · refine ⟨fun h1 ↦ (ht h1).elim, fun h2 ↦ ?_⟩
          have ht' : k.1 + 1 < t.1 := not_le.mp ht; have hik' : i.1 ≤ k.1 := hik
          have hti : i.castSucc < t := Fin.mk_lt_mk.mpr (by change i.1 < t.1; omega)
          rw [Fin.predAbove_of_castSucc_lt _ _ hti] at h2
          have h2' : t.1 - 1 ≤ k.1 := h2; omega
  rcases hex with ⟨k', hle, hiff⟩
  have hS' := preimage_smul_closed hle hS; have hT' := preimage_smul_closed hle hT
  obtain ⟨ePA⟩ := precomp_preserves_pullback i.predAboveOrderHom hle hiff S hS hS'
  obtain ⟨ePB⟩ := precomp_preserves_pullback i.predAboveOrderHom hle hiff T hT hT'
  exact isDecompTriple_iff.mpr ⟨k', _, _, isDecompAt_iff.mpr ⟨hS', hT',
    isCompl_preimage (X.map (homOfLE hle)).hom hc,
    ⟨((degeneracyFunctor i).mapIso eA).trans ePA⟩,
    ⟨((degeneracyFunctor i).mapIso eB).trans ePB⟩⟩⟩

private def quotientSimplexPrecompIso {m r : ℕ} [Finite G] (φ : Fin (m + 1) →o Fin (r + 1))
    (S : Slice r G) (S' : Slice m G) (hS : ∀ k : Fin (m + 1), S' k = S (φ k)) :
    φ.monotone.functor ⋙ quotientSimplex S ≅ quotientSimplex S' where
  hom :=
    { app := fun i ↦
        { hom := FintypeCat.homMk <| Quotient.lift (fun g : G ↦ (g : G ⧸ S' i))
            fun _ _ h ↦ Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <| by
              have h' : _ ∈ S (φ i) := (QuotientGroup.leftRel_apply).mp h
              rwa [hS i]
          comm := fun _ ↦ FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
      naturality := fun _ _ _ ↦ action_hom_ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  inv :=
    { app := fun i ↦
        { hom := FintypeCat.homMk <| Quotient.lift (fun g : G ↦ (g : G ⧸ S (φ i)))
            fun _ _ h ↦ Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <| by
              have h' : _ ∈ S' i := (QuotientGroup.leftRel_apply).mp h
              rwa [← hS i]
          comm := fun _ ↦ FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
      naturality := fun _ _ _ ↦ action_hom_ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  hom_inv_id := natTrans_ext_val fun _ q ↦ Quotient.inductionOn q fun _ ↦ rfl
  inv_hom_id := natTrans_ext_val fun _ q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Proposition 2.13 (face maps): For $j \in \{0, \dots, n\}$, $d_{j+1}$ induces
$B_{n+1}(G) \to B_n(G)$. -/
noncomputable def faceHom (j : Fin (n + 1)) :
    SimplicialBurnside (n + 1) G →+ SimplicialBurnside n G :=
  liftAddMonoidHom (fun X ↦ pi ((faceFunctor j.succ).obj X))
    (fun ⟨e⟩ ↦ pi_of_iso ⟨(faceFunctor j.succ).mapIso e⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.face_succ j))

lemma faceHom_def (j : Fin (n + 1)) :
    faceHom (G := G) j =
      liftAddMonoidHom (fun X ↦ pi ((faceFunctor j.succ).obj X))
        (fun ⟨e⟩ ↦ pi_of_iso ⟨(faceFunctor j.succ).mapIso e⟩)
        (fun h ↦ pi_eq_add_of_isDecompTriple (h.face_succ j)) := by rfl

@[simp] lemma faceHom_pi (j : Fin (n + 1)) (X : SimplicialGSet (n + 1) G) :
    faceHom j (pi X) = pi ((faceFunctor j.succ).obj X) := by
  rw [faceHom_def, liftAddMonoidHom_pi]

@[simp] lemma faceHom_sliceGen [Finite G] (j : Fin (n + 1)) (S : Slice (n + 1) G) :
    faceHom j (sliceGen S) = sliceGen (sliceFace j.succ S) := by
  rw [sliceGen_def, faceHom_pi, sliceGen_def]
  exact pi_congr (quotientSimplexPrecompIso (Fin.succAboveOrderEmb j.succ).toOrderHom S
    (sliceFace j.succ S) fun k ↦ sliceFace_apply j.succ S k)

/-- Proposition 2.13 (degeneracy maps): For $i \in \{0, \dots, n\}$, $s_i$ induces
$B_n(G) \to B_{n+1}(G)$. -/
noncomputable def degeneracyHom (i : Fin (n + 1)) :
    SimplicialBurnside n G →+ SimplicialBurnside (n + 1) G :=
  liftAddMonoidHom (fun X ↦ pi ((degeneracyFunctor i).obj X))
    (fun ⟨e⟩ ↦ pi_of_iso ⟨(degeneracyFunctor i).mapIso e⟩)
    (fun h ↦ pi_eq_add_of_isDecompTriple (h.degeneracy i))

lemma degeneracyHom_def (i : Fin (n + 1)) :
    degeneracyHom (G := G) i =
      liftAddMonoidHom (fun X ↦ pi ((degeneracyFunctor i).obj X))
        (fun ⟨e⟩ ↦ pi_of_iso ⟨(degeneracyFunctor i).mapIso e⟩)
        (fun h ↦ pi_eq_add_of_isDecompTriple (h.degeneracy i)) := by rfl

@[simp] lemma degeneracyHom_pi (i : Fin (n + 1)) (X : SimplicialGSet n G) :
    degeneracyHom i (pi X) = pi ((degeneracyFunctor i).obj X) := by
  rw [degeneracyHom_def, liftAddMonoidHom_pi]

@[simp] lemma degeneracyHom_sliceGen [Finite G] (i : Fin (n + 1)) (S : Slice n G) :
    degeneracyHom i (sliceGen S) = sliceGen (sliceDegeneracy i S) := by
  rw [sliceGen_def, degeneracyHom_pi, sliceGen_def]
  exact pi_congr (quotientSimplexPrecompIso i.predAboveOrderHom S (sliceDegeneracy i S)
    fun k ↦ sliceDegeneracy_apply i S k)

theorem faceHom_comp_faceHom {i j : Fin (n + 1)} (h : i ≤ j) :
    (faceHom (G := G) j).comp (faceHom i.castSucc) = (faceHom i).comp (faceHom j.succ) := by
  refine ext_pi fun X ↦ ?_; simp only [AddMonoidHom.comp_apply, faceHom_pi]
  have hid := congrArg (fun F : SimplicialGSet (n + 2) G ⥤ SimplicialGSet n G ↦ F.obj X)
    (faceFunctor_comp_faceFunctor (G := G) (Fin.succ_le_succ_iff.mpr h))
  change ((faceFunctor i.succ.castSucc ⋙ faceFunctor j.succ).obj X) = _ at hid
  have hcast : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  rw [hcast] at hid; exact congrArg pi hid

theorem degeneracyHom_comp_degeneracyHom {i j : Fin (n + 1)} (h : i ≤ j) :
    (degeneracyHom (G := G) i.castSucc).comp (degeneracyHom j) =
      (degeneracyHom j.succ).comp (degeneracyHom i) := by
  refine ext_pi fun X ↦ ?_; simp only [AddMonoidHom.comp_apply, degeneracyHom_pi]
  exact congrArg pi (congrArg (fun F : SimplicialGSet n G ⥤ SimplicialGSet (n + 2) G ↦ F.obj X)
    (degeneracyFunctor_comp_degeneracyFunctor (G := G) h))

theorem faceHom_comp_degeneracyHom_of_lt {i j : Fin (n + 1)} (h : i < j) :
    (faceHom (G := G) i.castSucc).comp (degeneracyHom j.succ) =
      (degeneracyHom j).comp (faceHom i) := by
  refine ext_pi fun X ↦ ?_; simp only [AddMonoidHom.comp_apply, faceHom_pi, degeneracyHom_pi]
  have hle : i.succ ≤ j.castSucc := Fin.mk_le_mk.mpr (by have h' : i.1 < j.1 := h; omega)
  have hid := congrArg (fun F : SimplicialGSet (n + 1) G ⥤ SimplicialGSet (n + 1) G ↦ F.obj X)
    (faceFunctor_comp_degeneracyFunctor_of_lt (G := G) hle)
  change ((degeneracyFunctor j.succ ⋙ faceFunctor i.succ.castSucc).obj X) = _ at hid
  have hcast : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  rw [hcast] at hid; exact congrArg pi hid

@[simp] theorem faceHom_comp_degeneracyHom_self (j : Fin (n + 1)) :
    (faceHom (G := G) j.castSucc).comp (degeneracyHom j.succ) =
      AddMonoidHom.id (SimplicialBurnside (n + 1) G) := by
  refine ext_pi fun X ↦ ?_
  simp only [AddMonoidHom.comp_apply, faceHom_pi, degeneracyHom_pi, AddMonoidHom.id_apply]
  have hid := congrArg (fun F : SimplicialGSet (n + 1) G ⥤ SimplicialGSet (n + 1) G ↦ F.obj X)
    (faceFunctor_comp_degeneracyFunctor_self (G := G) j.succ)
  change ((degeneracyFunctor j.succ ⋙ faceFunctor j.succ.castSucc).obj X) = X at hid
  have hcast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
  rw [hcast] at hid; exact congrArg pi hid

@[simp] theorem faceHom_comp_degeneracyHom_succ (j : Fin (n + 1)) :
    (faceHom (G := G) j).comp (degeneracyHom j) =
      AddMonoidHom.id (SimplicialBurnside n G) := by
  refine ext_pi fun X ↦ ?_
  simp only [AddMonoidHom.comp_apply, faceHom_pi, degeneracyHom_pi, AddMonoidHom.id_apply]
  exact congrArg pi (congrArg (fun F : SimplicialGSet n G ⥤ SimplicialGSet n G ↦ F.obj X)
    (faceFunctor_comp_degeneracyFunctor_succ (G := G) j))

theorem faceHom_comp_degeneracyHom_of_gt {i j : Fin (n + 1)} (h : j ≤ i) :
    (faceHom (G := G) i.succ).comp (degeneracyHom j.castSucc) =
      (degeneracyHom j).comp (faceHom i) := by
  refine ext_pi fun X ↦ ?_; simp only [AddMonoidHom.comp_apply, faceHom_pi, degeneracyHom_pi]
  have hlt : j.castSucc < i.succ := Fin.mk_lt_mk.mpr (by have h' : j.1 ≤ i.1 := h; omega)
  exact congrArg pi (congrArg
    (fun F : SimplicialGSet (n + 1) G ⥤ SimplicialGSet (n + 1) G ↦ F.obj X)
    (faceFunctor_comp_degeneracyFunctor_of_gt (G := G) hlt))

end SimplicialHomomorphisms

end Papers.arxiv_2109_12620
