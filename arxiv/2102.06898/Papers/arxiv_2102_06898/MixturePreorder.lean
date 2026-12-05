module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06898.MixtureSpace

/-!
# Mixture Subspaces, Dimension, Preorder Axioms, and Indifference Quotients

This module formalizes mixture subspaces, generated subspaces, mixture independence, mixture
dimension (`mixDim`), quotient mixture spaces by indifference (`\label{n:quotients}`), and the
decision-theoretic preorder axioms from McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`,
Sections 1, 2, 3.1, 5.1, and Appendix A).

## Main declarations

* `MixtureSubspace`, `MixtureSubspace.mixtureSpan`, `MixtureIndependent`,
  `exists_maximal_mixtureIndependent`, `cardSubOne`, `mixDim`: mixture subspaces, independence,
  and mixture dimension.
* `IsMixturePreorder` (`SI`), `IsIndep` (`Ind`), `IsMixtureContinuous` (`MC`),
  `IsHersteinMilnor` (`HM`), `IsWeaklyContinuous` (`WCon`), `IsAumannContinuous` (`Au`),
  `IsMultiRep`, `HasMultiRep` (`MR`), `IsStrictlyIncreasing`, `IsStrictMultiRep`,
  `HasStrictMultiRep` (`SMR`), `PreorderGraph`, `StrictPreorderGraph`, `WeaklyDominates`,
  `HasCountableDomination` (`CD`), `HasSingletonDomination` (`SD`), `IsArchimedeanDom` (`Ar`),
  `IsVNMArchimedean`: preorder axioms and domination relations.
* `QuotientMixture`, `quotientMixture_hasMultiRep_iff`: quotient by indifference
  (`\label{n:quotients}`).

## Source correspondence

* `main.tex`:
  * Section 1 & Section 2 (lines 525–546, 691–802, 869–884): `MixtureSubspace`, `mixtureSpan`,
    `MixtureIndependent`, `mixDim`, `IsMixturePreorder`, `IsMixtureContinuous`, `HasMultiRep`,
    `WeaklyDominates`, `HasCountableDomination`.
  * Footnote `\label{n:aumann}` (lines 759–771): `IsAumannContinuous`.
  * Footnote `\label{n:quotients}` (line 826): `QuotientMixture`,
    `quotientMixture_hasMultiRep_iff`.
  * Section 3.1 (lines 1104–1125): `StrictPreorderGraph`, `IsArchimedeanDom`,
    `IsVNMArchimedean`, `HasSingletonDomination`.
  * Section 5.1 (lines 2038–2044): `IsStrictlyIncreasing`, `IsStrictMultiRep`,
    `HasStrictMultiRep`.
  * Appendix A (lines 2336–2402): `IsIndep`, `IsWeaklyContinuous`, `IsHersteinMilnor`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

/-! ### Mixture Subspaces, Independence, and Dimension -/

/-- A mixture subspace of `M`: a nonempty subset closed under mixing. -/
structure MixtureSubspace (M : Type*) [MixtureSpace M] where
  /-- Underlying subset of `M`. -/
  carrier : Set M
  /-- Nonemptiness of the subspace. -/
  nonempty' : carrier.Nonempty
  /-- Closure under mixing. -/
  mix_mem' : ∀ {x y : M}, x ∈ carrier → y ∈ carrier → ∀ α : unitInterval,
    MixtureSpace.mix x y α ∈ carrier

namespace MixtureSubspace

variable {M : Type*} [MixtureSpace M]

instance : SetLike (MixtureSubspace M) M where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

instance : PartialOrder (MixtureSubspace M) := PartialOrder.ofSetLike (MixtureSubspace M)

@[ext]
theorem ext {S₁ S₂ : MixtureSubspace M} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

theorem nonempty (S : MixtureSubspace M) : (S : Set M).Nonempty := S.nonempty'

theorem mix_mem (S : MixtureSubspace M) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    (α : unitInterval) : MixtureSpace.mix x y α ∈ S :=
  S.mix_mem' hx hy α

/-- Every mixture subspace is a `MixtureSpace` under the restricted mixing operation. -/
instance instMixtureSpace (S : MixtureSubspace M) : MixtureSpace S where
  nonempty := S.nonempty.to_subtype
  mix x y α := ⟨MixtureSpace.mix x.1 y.1 α, S.mix_mem x.2 y.2 α⟩
  mix_symm x y α := Subtype.ext (MixtureSpace.mix_symm x.1 y.1 α)
  mix_self x α := Subtype.ext (MixtureSpace.mix_self x.1 α)
  mix_left_cancel x y z α hα h :=
    Subtype.ext (MixtureSpace.mix_left_cancel x.1 y.1 z.1 α hα (congrArg Subtype.val h))
  mix_assoc x y z α β h := Subtype.ext (MixtureSpace.mix_assoc x.1 y.1 z.1 α β h)

@[simp]
theorem coe_mix (S : MixtureSubspace M) (x y : S) (α : unitInterval) :
    ((MixtureSpace.mix x y α : S) : M) = MixtureSpace.mix x.1 y.1 α :=
  rfl

/-- Inclusion homomorphism of a mixture subspace into the ambient mixture space. -/
def subtype (S : MixtureSubspace M) : MixtureHom S M where
  toFun x := x.1
  map_mix' _ _ _ := rfl

@[simp]
theorem subtype_apply (S : MixtureSubspace M) (x : S) : S.subtype x = x.1 :=
  rfl

/-- The top mixture subspace `univ`. -/
instance : Top (MixtureSubspace M) where
  top :=
    { carrier := Set.univ
      nonempty' := ⟨Classical.arbitrary M, Set.mem_univ _⟩
      mix_mem' := fun _ _ _ ↦ Set.mem_univ _ }

@[simp]
theorem mem_top (x : M) : x ∈ (⊤ : MixtureSubspace M) := Set.mem_univ x

/-- The smallest mixture subspace containing a nonempty set `A`. -/
def mixtureSpan (A : Set M) (hA : A.Nonempty) : MixtureSubspace M where
  carrier := ⋂ (S : MixtureSubspace M) (_ : A ⊆ S), (S : Set M)
  nonempty' :=
    let ⟨a, ha⟩ := hA
    ⟨a, Set.mem_iInter₂.mpr fun _ hAS ↦ hAS ha⟩
  mix_mem' := fun hx hy α ↦
    Set.mem_iInter₂.mpr fun S hAS ↦
      S.mix_mem (Set.mem_iInter₂.mp hx S hAS) (Set.mem_iInter₂.mp hy S hAS) α

theorem subset_mixtureSpan {A : Set M} (hA : A.Nonempty) : A ⊆ mixtureSpan A hA :=
  fun _ ha ↦ Set.mem_iInter₂.mpr fun _ hAS ↦ hAS ha

theorem mixtureSpan_le {A : Set M} (hA : A.Nonempty) {S : MixtureSubspace M} (hAS : A ⊆ S) :
    mixtureSpan A hA ≤ S :=
  fun _ hx ↦ Set.mem_iInter₂.mp hx S hAS

theorem mixtureSpan_mono {A B : Set M} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ⊆ B) :
    mixtureSpan A hA ≤ mixtureSpan B hB :=
  mixtureSpan_le hA (hAB.trans (subset_mixtureSpan hB))

@[simp]
theorem mixtureSpan_singleton (x : M) :
    (mixtureSpan ({x} : Set M) (Set.singleton_nonempty x) : Set M) = {x} := by
  apply Set.Subset.antisymm
  · let S : MixtureSubspace M :=
      { carrier := {x}
        nonempty' := Set.singleton_nonempty x
        mix_mem' := by
          intro a b ha hb α
          rw [Set.mem_singleton_iff] at ha hb
          rw [ha, hb]
          exact MixtureSpace.mix_self x α }
    exact mixtureSpan_le (Set.singleton_nonempty x) (S := S) (Set.Subset.refl _)
  · exact subset_mixtureSpan (Set.singleton_nonempty x)

end MixtureSubspace

/-- A subset `A` of a mixture space is mixture independent if disjoint nonempty subsets of `A`
generate disjoint mixture subspaces. -/
def MixtureIndependent {M : Type*} [MixtureSpace M] (A : Set M) : Prop :=
  ∀ (A₁ A₂ : Set M) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty),
    A₁ ⊆ A → A₂ ⊆ A → Disjoint A₁ A₂ →
    Disjoint (MixtureSubspace.mixtureSpan A₁ h₁ : Set M)
      (MixtureSubspace.mixtureSpan A₂ h₂ : Set M)

theorem mixtureIndependent_singleton {M : Type*} [MixtureSpace M] (x : M) :
    MixtureIndependent ({x} : Set M) := by
  intro A₁ A₂ h₁ h₂ hA₁ hA₂ hdisj
  have h1eq : A₁ = {x} := Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨h₁, fun y hy ↦ Set.mem_singleton_iff.mp (hA₁ hy)⟩
  have h2eq : A₂ = {x} := Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨h₂, fun y hy ↦ Set.mem_singleton_iff.mp (hA₂ hy)⟩
  subst h1eq h2eq
  exact absurd (Set.mem_singleton x) (Set.disjoint_left.mp hdisj (Set.mem_singleton x))

theorem mixtureIndependent_mono {M : Type*} [MixtureSpace M] {A B : Set M}
    (hAB : A ⊆ B) (hB : MixtureIndependent B) : MixtureIndependent A :=
  fun A₁ A₂ h₁ h₂ h₁A h₂A ↦ hB A₁ A₂ h₁ h₂ (h₁A.trans hAB) (h₂A.trans hAB)

private theorem mixtureIndependent_of_directed {M : Type*} [MixtureSpace M]
    (c : Set (Set M)) (hc : IsChain (· ⊆ ·) c)
    (hmem : ∀ A ∈ c, MixtureIndependent A) : MixtureIndependent (⋃₀ c) := by
  intro A₁ A₂ h₁ h₂ h₁U h₂U hdisj
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hfin : ∀ (A : Set M) (hA : A.Nonempty) {y : M},
      y ∈ MixtureSubspace.mixtureSpan A hA →
      ∃ F : Finset M, ∃ hF : (F : Set M).Nonempty,
        (F : Set M) ⊆ A ∧ y ∈ MixtureSubspace.mixtureSpan (F : Set M) hF := by
    intro A hA y hy
    let S : MixtureSubspace M :=
      { carrier := {z | ∃ F : Finset M, ∃ hF : (F : Set M).Nonempty,
          (F : Set M) ⊆ A ∧ z ∈ MixtureSubspace.mixtureSpan (F : Set M) hF}
        nonempty' :=
          let ⟨a, ha⟩ := hA
          ⟨a, {a}, ⟨a, Finset.mem_singleton_self a⟩, by simpa using ha,
            MixtureSubspace.subset_mixtureSpan _ (Finset.mem_singleton_self a)⟩
        mix_mem' := by
          rintro u v ⟨F₁, hF₁, hsub₁, hu⟩ ⟨F₂, hF₂, hsub₂, hv⟩ α
          classical
          have hsub12 : ((F₁ ∪ F₂ : Finset M) : Set M) ⊆ A := by
            rw [Finset.coe_union]
            exact Set.union_subset hsub₁ hsub₂
          let hF12 : ((F₁ ∪ F₂ : Finset M) : Set M).Nonempty :=
            hF₁.mono (Finset.coe_subset.mpr Finset.subset_union_left)
          refine ⟨F₁ ∪ F₂, hF12, hsub12, ?_⟩
          have hu' : u ∈ MixtureSubspace.mixtureSpan ((F₁ ∪ F₂ : Finset M) : Set M) hF12 :=
            MixtureSubspace.mixtureSpan_mono hF₁ hF12
              (Finset.coe_subset.mpr Finset.subset_union_left) hu
          have hv' : v ∈ MixtureSubspace.mixtureSpan ((F₁ ∪ F₂ : Finset M) : Set M) hF12 :=
            MixtureSubspace.mixtureSpan_mono hF₂ hF12
              (Finset.coe_subset.mpr Finset.subset_union_right) hv
          exact (MixtureSubspace.mixtureSpan _ hF12).mix_mem hu' hv' α }
    have hAS : A ⊆ S := fun a ha ↦
      ⟨{a}, ⟨a, Finset.mem_singleton_self a⟩, by simpa using ha,
        MixtureSubspace.subset_mixtureSpan _ (Finset.mem_singleton_self a)⟩
    exact MixtureSubspace.mixtureSpan_le hA hAS hy
  obtain ⟨F₁, hF₁, hF₁A, hxF₁⟩ := hfin A₁ h₁ hx₁
  obtain ⟨F₂, hF₂, hF₂A, hxF₂⟩ := hfin A₂ h₂ hx₂
  classical
  have hF_in_chain : ∀ F : Finset M, (F : Set M) ⊆ ⋃₀ c →
      ∃ B ∈ c, (F : Set M) ⊆ B := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      rcases h₁ with ⟨a, ha⟩
      rcases Set.mem_sUnion.mp (h₁U ha) with ⟨B, hBc, _⟩
      exact ⟨B, hBc, by simp⟩
    | insert a s ha ih =>
      intro hsub
      rcases ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a s)) hsub) with
        ⟨B₁, hB₁, hsB₁⟩
      rcases Set.mem_sUnion.mp (hsub (Finset.mem_insert_self a s)) with ⟨B₂, hB₂, haB₂⟩
      rcases hc.total hB₁ hB₂ with h12 | h21
      · refine ⟨B₂, hB₂, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨haB₂, hsB₁.trans h12⟩
      · refine ⟨B₁, hB₁, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨h21 haB₂, hsB₁⟩
  obtain ⟨B₁, hB₁, hF₁B₁⟩ := hF_in_chain F₁ (hF₁A.trans h₁U)
  obtain ⟨B₂, hB₂, hF₂B₂⟩ := hF_in_chain F₂ (hF₂A.trans h₂U)
  rcases hc.total hB₁ hB₂ with h12 | h21
  · exact Set.disjoint_left.mp
      (hmem B₂ hB₂ (F₁ : Set M) (F₂ : Set M) hF₁ hF₂ (hF₁B₁.trans h12) hF₂B₂
        (hdisj.mono hF₁A hF₂A)) hxF₁ hxF₂
  · exact Set.disjoint_left.mp
      (hmem B₁ hB₁ (F₁ : Set M) (F₂ : Set M) hF₁ hF₂ hF₁B₁ (hF₂B₂.trans h21)
        (hdisj.mono hF₁A hF₂A)) hxF₁ hxF₂

/-- Every mixture space has a maximal mixture-independent subset. -/
theorem exists_maximal_mixtureIndependent (M : Type*) [MixtureSpace M] :
    ∃ A : Set M, A.Nonempty ∧ MixtureIndependent A ∧
      ∀ B : Set M, A ⊆ B → MixtureIndependent B → B = A := by
  let S : Set (Set M) := {A : Set M | A.Nonempty ∧ MixtureIndependent A}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ z ∈ c, z ⊆ ub := by
    intro c hcS hch ⟨y, hy⟩
    refine ⟨⋃₀ c, ⟨?_, mixtureIndependent_of_directed c hch fun B hBc ↦ (hcS hBc).2⟩,
      fun _ hz ↦ Set.subset_sUnion_of_mem hz⟩
    rcases (hcS hy).1 with ⟨a, ha⟩
    exact ⟨a, Set.mem_sUnion_of_mem ha hy⟩
  obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
  have hx₀ : ({x₀} : Set M) ∈ S := ⟨Set.singleton_nonempty x₀, mixtureIndependent_singleton x₀⟩
  obtain ⟨A, -, hAS, hmax⟩ := zorn_subset_nonempty S hchain {x₀} hx₀
  refine ⟨A, hAS.1, hAS.2, fun B hAB hB ↦ ?_⟩
  have hBS : B ∈ S := ⟨hAS.1.mono hAB, hB⟩
  exact Set.Subset.antisymm (hmax hBS hAB) hAB

theorem mixtureIndependent_iff {M : Type*} [MixtureSpace M] (A : Set M) :
    MixtureIndependent A ↔
      ∀ (A₁ A₂ : Set M) (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty),
        A₁ ⊆ A → A₂ ⊆ A → Disjoint A₁ A₂ →
        Disjoint (MixtureSubspace.mixtureSpan A₁ h₁ : Set M)
          (MixtureSubspace.mixtureSpan A₂ h₂ : Set M) :=
  Iff.rfl

/-- Cardinal minus one: `sInf {d | c ≤ d + 1}`, giving `d` on `d + 1` and `c` on infinite `c`. -/
noncomputable def cardSubOne (c : Cardinal) : Cardinal :=
  sInf {d : Cardinal | c ≤ d + 1}

theorem cardSubOne_def (c : Cardinal) : cardSubOne c = sInf {d : Cardinal | c ≤ d + 1} :=
  rfl

@[simp]
theorem cardSubOne_add_one (d : Cardinal) : cardSubOne (d + 1) = d := by
  apply le_antisymm
  · exact csInf_le' (le_rfl : d + 1 ≤ d + 1)
  · refine le_csInf ⟨d, (le_rfl : d + 1 ≤ d + 1)⟩ fun b hb ↦ ?_
    have hb' : d + 1 ≤ b + 1 := hb
    by_cases hinf : Cardinal.aleph0 ≤ b
    · have h1 : (1 : Cardinal) ≤ b := le_trans (by simp) hinf
      have hadd : b + 1 = b := by rw [Cardinal.add_eq_max hinf, max_eq_left h1]
      rw [hadd] at hb'
      exact le_trans le_self_add hb'
    · rw [not_le, Cardinal.lt_aleph0] at hinf
      rcases hinf with ⟨n, rfl⟩
      have hn1 : (n : Cardinal) + 1 < Cardinal.aleph0 :=
        Cardinal.lt_aleph0.mpr ⟨n + 1, by simp⟩
      have hd_lt : d < Cardinal.aleph0 :=
        lt_of_le_of_lt le_self_add (lt_of_le_of_lt hb' hn1)
      rw [Cardinal.lt_aleph0] at hd_lt
      rcases hd_lt with ⟨m, rfl⟩
      exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (by exact_mod_cast hb'))

@[simp]
theorem cardSubOne_zero : cardSubOne 0 = 0 :=
  le_zero_iff.mp (csInf_le' (by simp : (0 : Cardinal) ≤ 0 + 1))

@[simp]
theorem cardSubOne_one : cardSubOne 1 = 0 := by
  simpa using cardSubOne_add_one 0

theorem cardSubOne_of_aleph0_le {c : Cardinal} (hc : Cardinal.aleph0 ≤ c) :
    cardSubOne c = c := by
  have h1le : (1 : Cardinal) ≤ c := le_trans (by simp) hc
  have hadd : c + 1 = c := by
    rw [Cardinal.add_eq_max hc, max_eq_left h1le]
  nth_rw 1 [← hadd]
  exact cardSubOne_add_one c

theorem cardSubOne_mono : Monotone cardSubOne := by
  intro a b hab
  refine le_csInf ⟨b, by simp⟩ fun d hd ↦ ?_
  exact csInf_le' (hab.trans hd)

/-- The mixture dimension `dim M` of a mixture space `M`, defined as `|A| - 1` for a maximal
mixture-independent subset `A` (shown well-defined in `ConeCharacterization`). -/
noncomputable def mixDim.{u} (M : Type u) [MixtureSpace M] : Cardinal.{u} :=
  let A : Set M := Classical.choose (exists_maximal_mixtureIndependent M)
  cardSubOne.{u} (Cardinal.mk.{u} A)

theorem mixDim_def.{u} (M : Type u) [MixtureSpace M] :
    mixDim.{u} M =
      let A : Set M := Classical.choose (exists_maximal_mixtureIndependent M)
      cardSubOne.{u} (Cardinal.mk.{u} A) :=
  rfl

/-! ### Decision-Theoretic Axioms on Preordered Mixture Spaces -/

/-- Strong independence (`SI`): `x ≿ y ↔ x α z ≿ y α z` for all `α ∈ (0, 1)`. -/
class IsMixturePreorder (M : Type*) [MixtureSpace M] [Preorder M] : Prop where
  /-- Mixing with `z` preserves and reflects preference for `α ∈ (0, 1)`. -/
  mix_le_mix_iff : ∀ (x y z : M) (α : unitInterval),
    0 < α → α < 1 → (x ≤ y ↔ MixtureSpace.mix x z α ≤ MixtureSpace.mix y z α)

section Axioms

variable (M : Type*) [MixtureSpace M] [Preorder M]

/-- Independence (`Ind`): `x ≿ y → x α z ≿ y α z` for all `α ∈ (0, 1)`. -/
def IsIndep : Prop :=
  ∀ (x y z : M) (α : unitInterval),
    0 < α → α < 1 → x ≤ y → MixtureSpace.mix x z α ≤ MixtureSpace.mix y z α

/-- Mixture continuity (`MC`): if `x α y ≻ z` for all `α ∈ (0, 1]`, then `y ≿ z`. -/
def IsMixtureContinuous : Prop :=
  ∀ x y z : M, (∀ α : unitInterval, 0 < α → z < MixtureSpace.mix x y α) → z ≤ y

/-- Herstein–Milnor continuity (`HM`): upper and lower interval sets are closed in `[0, 1]`. -/
def IsHersteinMilnor : Prop :=
  ∀ x y z : M,
    IsClosed {α : unitInterval | z ≤ MixtureSpace.mix x y α} ∧
    IsClosed {α : unitInterval | MixtureSpace.mix x y α ≤ z}

/-- Weak continuity (`WCon`): `{α ∈ [0, 1] | x α y ≿ z α w}` is closed in `[0, 1]`. -/
def IsWeaklyContinuous : Prop :=
  ∀ x y z w : M,
    IsClosed {α : unitInterval | MixtureSpace.mix z w α ≤ MixtureSpace.mix x y α}

/-- Aumann's continuity axiom `Au` (`\label{n:aumann}`):
if `x α y ≻ z` for all `α ∈ (0, 1]`, then `¬(z ≻ y)`. -/
def IsAumannContinuous : Prop :=
  ∀ x y z : M, (∀ α : unitInterval, 0 < α → z < MixtureSpace.mix x y α) → ¬(y < z)

/-- A mixture-preserving multi-representation `U` of `(M, ≿)`. -/
def IsMultiRep (U : Set (MixtureHom M ℝ)) : Prop :=
  U.Nonempty ∧ ∀ x y : M, y ≤ x ↔ ∀ u ∈ U, u y ≤ u x

/-- Existence of a mixture-preserving multi-representation (`MR`). -/
def HasMultiRep : Prop :=
  ∃ U : Set (MixtureHom M ℝ), IsMultiRep M U

/-- A function `f : M → ℝ` is strictly increasing if it is monotone and strictly monotone. -/
def IsStrictlyIncreasing (f : M → ℝ) : Prop :=
  Monotone f ∧ StrictMono f

/-- A strict mixture-preserving multi-representation `U` of `(M, ≿)`. -/
def IsStrictMultiRep (U : Set (MixtureHom M ℝ)) : Prop :=
  IsMultiRep M U ∧ ∀ u ∈ U, IsStrictlyIncreasing (M := M) u

/-- Existence of a strict mixture-preserving multi-representation (`SMR`). -/
def HasStrictMultiRep : Prop :=
  ∃ U : Set (MixtureHom M ℝ), IsStrictMultiRep M U

/-- The graph `Γ_≿` of the weak preference relation, consisting of `(x, y)` with `x ≿ y`. -/
def PreorderGraph : Set (M × M) :=
  {p : M × M | p.2 ≤ p.1}

/-- The graph `Γ_≻` of the strict preference relation, consisting of `(x, y)` with `x ≻ y`. -/
def StrictPreorderGraph : Set (M × M) :=
  {p : M × M | p.2 < p.1}

/-- Weak dominance on pairs: `(x, y)` weakly dominates `(s, t)` if `x α t ≿ y α s` for some
`α ∈ (0, 1)`. -/
def WeaklyDominates (p q : M × M) : Prop :=
  ∃ α : unitInterval, 0 < α ∧ α < 1 ∧ MixtureSpace.mix p.2 q.1 α ≤ MixtureSpace.mix p.1 q.2 α

/-- Countable domination (`CD`): there is a countable `D ⊆ Γ_≿` weakly dominating every pair
in `Γ_≿`. -/
def HasCountableDomination : Prop :=
  ∃ D : Set (M × M), D ⊆ PreorderGraph M ∧ D.Countable ∧
    ∀ q ∈ PreorderGraph M, ∃ p ∈ D, WeaklyDominates M p q

/-- Singleton domination (`SD`): some pair in `Γ_≿` weakly dominates every pair in `Γ_≿`. -/
def HasSingletonDomination : Prop :=
  ∃ p ∈ PreorderGraph M, ∀ q ∈ PreorderGraph M, WeaklyDominates M p q

/-- Archimedean axiom (`Ar`): every pair in `Γ_≻` weakly dominates every pair in `Γ_≿`. -/
def IsArchimedeanDom : Prop :=
  ∀ p ∈ StrictPreorderGraph M, ∀ q ∈ PreorderGraph M, WeaklyDominates M p q

theorem isArchimedeanDom_iff :
    IsArchimedeanDom M ↔
      ∀ p ∈ StrictPreorderGraph M, ∀ q ∈ PreorderGraph M, WeaklyDominates M p q :=
  Iff.rfl

/-- Von Neumann–Morgenstern Archimedean axiom: if `x ≻ y ≻ z`, then `x α z ≻ y ≻ x β z`
for some `α, β ∈ (0, 1)`. -/
def IsVNMArchimedean : Prop :=
  ∀ x y z : M, y < x → z < y →
    (∃ α : unitInterval, 0 < α ∧ α < 1 ∧ y < MixtureSpace.mix x z α) ∧
    (∃ β : unitInterval, 0 < β ∧ β < 1 ∧ MixtureSpace.mix x z β < y)

theorem isVNMArchimedean_iff :
    IsVNMArchimedean M ↔
      ∀ x y z : M, y < x → z < y →
        (∃ α : unitInterval, 0 < α ∧ α < 1 ∧ y < MixtureSpace.mix x z α) ∧
        (∃ β : unitInterval, 0 < β ∧ β < 1 ∧ MixtureSpace.mix x z β < y) :=
  Iff.rfl

theorem isIndep_iff :
    IsIndep M ↔
      ∀ (x y z : M) (α : unitInterval),
        0 < α → α < 1 → x ≤ y → MixtureSpace.mix x z α ≤ MixtureSpace.mix y z α :=
  Iff.rfl

theorem isMixtureContinuous_iff :
    IsMixtureContinuous M ↔
      ∀ x y z : M, (∀ α : unitInterval, 0 < α → z < MixtureSpace.mix x y α) → z ≤ y :=
  Iff.rfl

theorem isHersteinMilnor_iff :
    IsHersteinMilnor M ↔
      ∀ x y z : M,
        IsClosed {α : unitInterval | z ≤ MixtureSpace.mix x y α} ∧
        IsClosed {α : unitInterval | MixtureSpace.mix x y α ≤ z} :=
  Iff.rfl

theorem isWeaklyContinuous_iff :
    IsWeaklyContinuous M ↔
      ∀ x y z w : M,
        IsClosed {α : unitInterval | MixtureSpace.mix z w α ≤ MixtureSpace.mix x y α} :=
  Iff.rfl

theorem isAumannContinuous_iff :
    IsAumannContinuous M ↔
      ∀ x y z : M, (∀ α : unitInterval, 0 < α → z < MixtureSpace.mix x y α) → ¬(y < z) :=
  Iff.rfl

theorem isMultiRep_iff (U : Set (MixtureHom M ℝ)) :
    IsMultiRep M U ↔ U.Nonempty ∧ ∀ x y : M, y ≤ x ↔ ∀ u ∈ U, u y ≤ u x :=
  Iff.rfl

theorem hasMultiRep_iff :
    HasMultiRep M ↔ ∃ U : Set (MixtureHom M ℝ), IsMultiRep M U :=
  Iff.rfl

omit [MixtureSpace M] in
theorem isStrictlyIncreasing_iff (f : M → ℝ) :
    IsStrictlyIncreasing (M := M) f ↔ Monotone f ∧ StrictMono f :=
  Iff.rfl

theorem isStrictMultiRep_iff (U : Set (MixtureHom M ℝ)) :
    IsStrictMultiRep M U ↔ IsMultiRep M U ∧ ∀ u ∈ U, IsStrictlyIncreasing (M := M) u :=
  Iff.rfl

theorem hasStrictMultiRep_iff :
    HasStrictMultiRep M ↔ ∃ U : Set (MixtureHom M ℝ), IsStrictMultiRep M U :=
  Iff.rfl

theorem weaklyDominates_iff (p q : M × M) :
    WeaklyDominates M p q ↔
      ∃ α : unitInterval, 0 < α ∧ α < 1 ∧ MixtureSpace.mix p.2 q.1 α ≤ MixtureSpace.mix p.1 q.2 α :=
  Iff.rfl

theorem hasCountableDomination_iff :
    HasCountableDomination M ↔
      ∃ D : Set (M × M), D ⊆ PreorderGraph M ∧ D.Countable ∧
        ∀ q ∈ PreorderGraph M, ∃ p ∈ D, WeaklyDominates M p q :=
  Iff.rfl

theorem hasSingletonDomination_iff :
    HasSingletonDomination M ↔
      ∃ p ∈ PreorderGraph M, ∀ q ∈ PreorderGraph M, WeaklyDominates M p q :=
  Iff.rfl

end Axioms

section PreorderLemmas

variable {M : Type*} [Preorder M]

@[simp]
theorem mem_preorderGraph_iff (p : M × M) : p ∈ PreorderGraph M ↔ p.2 ≤ p.1 := Iff.rfl

@[simp]
theorem mem_strictPreorderGraph_iff (p : M × M) : p ∈ StrictPreorderGraph M ↔ p.2 < p.1 := Iff.rfl

theorem strictPreorderGraph_subset_preorderGraph :
    StrictPreorderGraph M ⊆ PreorderGraph M :=
  fun _ hp ↦ le_of_lt hp

variable [MixtureSpace M]

theorem isMixturePreorder_imp_isIndep [IsMixturePreorder M] : IsIndep M :=
  fun x y z α h0 h1 hxy ↦ (IsMixturePreorder.mix_le_mix_iff x y z α h0 h1).mp hxy

theorem mix_le_mix_iff_right [IsMixturePreorder M] (x y z : M) {α : unitInterval}
    (h0 : 0 < α) (h1 : α < 1) :
    x ≤ y ↔ MixtureSpace.mix z x α ≤ MixtureSpace.mix z y α := by
  rw [MixtureSpace.mix_symm z x α, MixtureSpace.mix_symm z y α]
  have h0' : (0 : ℝ) < unitInterval.symm α := sub_pos.mpr h1
  have h1' : (unitInterval.symm α : ℝ) < 1 := sub_lt_self (1 : ℝ) h0
  exact IsMixturePreorder.mix_le_mix_iff x y z (unitInterval.symm α) h0' h1'

theorem mix_lt_mix_iff_left [IsMixturePreorder M] (x y z : M) {α : unitInterval}
    (h0 : 0 < α) (h1 : α < 1) :
    x < y ↔ MixtureSpace.mix x z α < MixtureSpace.mix y z α := by
  simp only [lt_iff_le_not_ge, ← IsMixturePreorder.mix_le_mix_iff _ _ z α h0 h1]

theorem mix_lt_mix_iff_right [IsMixturePreorder M] (x y z : M) {α : unitInterval}
    (h0 : 0 < α) (h1 : α < 1) :
    x < y ↔ MixtureSpace.mix z x α < MixtureSpace.mix z y α := by
  simp only [lt_iff_le_not_ge, ← mix_le_mix_iff_right _ _ z h0 h1]

theorem mix_le_mix_of_le [IsMixturePreorder M] {x₁ x₂ y₁ y₂ : M}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (α : unitInterval) :
    MixtureSpace.mix x₁ y₁ α ≤ MixtureSpace.mix x₂ y₂ α := by
  by_cases h0 : α = 0
  · subst h0; simpa using hy
  · by_cases h1 : α = 1
    · subst h1; simpa using hx
    · have h0' : (0 : ℝ) < α := lt_of_le_of_ne α.2.1 (fun hs ↦ h0 (Subtype.ext hs.symm))
      have h1' : (α : ℝ) < 1 := lt_of_le_of_ne α.2.2 (fun hs ↦ h1 (Subtype.ext hs))
      calc MixtureSpace.mix x₁ y₁ α
          ≤ MixtureSpace.mix x₂ y₁ α :=
            (IsMixturePreorder.mix_le_mix_iff x₁ x₂ y₁ α h0' h1').mp hx
        _ ≤ MixtureSpace.mix x₂ y₂ α :=
            (mix_le_mix_iff_right y₁ y₂ x₂ h0' h1').mp hy

end PreorderLemmas

/-! ### Quotient Mixture Space by Indifference (`\label{n:quotients}`) -/

/-- Indifference setoid on a preordered mixture space: `x ≈ y ↔ x ≤ y ∧ y ≤ x`. -/
@[instance_reducible]
def indifferenceSetoid (M : Type*) [Preorder M] : Setoid M where
  r x y := x ≤ y ∧ y ≤ x
  iseqv :=
    { refl := fun _ ↦ ⟨le_rfl, le_rfl⟩
      symm := fun ⟨hxy, hyx⟩ ↦ ⟨hyx, hxy⟩
      trans := fun ⟨hxy, hyx⟩ ⟨hyz, hzy⟩ ↦ ⟨hxy.trans hyz, hzy.trans hyx⟩ }

/-- Quotient of a preordered mixture space by indifference (`M / ∼`). -/
def QuotientMixture (M : Type*) [Preorder M] : Type _ :=
  Quotient (indifferenceSetoid M)

section Quotient

variable {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]

instance instMixtureSpaceQuotientMixture : MixtureSpace (QuotientMixture M) where
  nonempty := ⟨Quotient.mk (indifferenceSetoid M) (Classical.arbitrary M)⟩
  mix a b α :=
    Quotient.lift₂
      (fun x y ↦
        (Quotient.mk (indifferenceSetoid M) (MixtureSpace.mix x y α) : QuotientMixture M))
      (fun _ _ _ _ ha hb ↦ by
        rcases ha with ⟨ha1, ha2⟩
        rcases hb with ⟨hb1, hb2⟩
        exact Quotient.sound ⟨mix_le_mix_of_le ha1 hb1 α, mix_le_mix_of_le ha2 hb2 α⟩)
      a b
  mix_symm a b α := Quotient.inductionOn₂ a b fun x y ↦
    Quotient.sound (by rw [MixtureSpace.mix_symm])
  mix_self a α := Quotient.inductionOn a fun x ↦
    Quotient.sound (by rw [MixtureSpace.mix_self])
  mix_left_cancel a b c α hα h := by
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        induction c using Quotient.inductionOn with
        | h z =>
          have hrel := Quotient.exact h
          apply Quotient.sound
          by_cases h1 : α = 1
          · subst h1
            simpa using hrel
          · have h0' : (0 : ℝ) < α := lt_of_le_of_ne α.2.1 (fun hs ↦ hα (Subtype.ext hs.symm))
            have h1' : (α : ℝ) < 1 := lt_of_le_of_ne α.2.2 (fun hs ↦ h1 (Subtype.ext hs))
            exact ⟨(IsMixturePreorder.mix_le_mix_iff x y z α h0' h1').mpr hrel.1,
              (IsMixturePreorder.mix_le_mix_iff y x z α h0' h1').mpr hrel.2⟩
  mix_assoc a b c α β hab :=
    Quotient.inductionOn₃ a b c fun x y z ↦
      Quotient.sound (by rw [MixtureSpace.mix_assoc x y z α β hab])

instance instPartialOrderQuotientMixture : PartialOrder (QuotientMixture M) where
  le a b := Quotient.liftOn₂ a b (fun x y ↦ x ≤ y)
    (fun _ _ _ _ hx hy ↦ propext ⟨fun h ↦ hx.2.trans (h.trans hy.1),
      fun h ↦ hx.1.trans (h.trans hy.2)⟩)
  le_refl a := Quotient.inductionOn a fun x ↦ le_refl x
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 ↦ le_trans h1 h2
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h1 h2 ↦ Quotient.sound ⟨h1, h2⟩

instance instIsMixturePreorderQuotientMixture : IsMixturePreorder (QuotientMixture M) where
  mix_le_mix_iff a b c α h0 h1 := by
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        induction c using Quotient.inductionOn with
        | h z =>
          exact IsMixturePreorder.mix_le_mix_iff x y z α h0 h1

end Quotient

section QuotientMk

variable (M : Type*) [MixtureSpace M] [Preorder M] [IsMixturePreorder M]

/-- Quotient projection `M → QuotientMixture M` as a mixture homomorphism. -/
def quotientMixtureMk : MixtureHom M (QuotientMixture M) where
  toFun := Quotient.mk (indifferenceSetoid M)
  map_mix' _ _ _ := rfl

end QuotientMk

section QuotientThm

variable {M : Type*} [MixtureSpace M] [Preorder M] [IsMixturePreorder M]

theorem quotientMixtureMk_apply (x : M) :
    quotientMixtureMk M x = Quotient.mk (indifferenceSetoid M) x :=
  rfl

@[simp]
theorem quotientMixtureMk_le_iff (x y : M) :
    quotientMixtureMk M x ≤ quotientMixtureMk M y ↔ x ≤ y :=
  Iff.rfl

private def liftQuotientHom (u : MixtureHom M ℝ)
    (hu : ∀ x y, (indifferenceSetoid M).r x y → u x = u y) :
    MixtureHom (QuotientMixture M) ℝ where
  toFun := Quotient.lift u hu
  map_mix' a b α := by
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        exact u.map_mix x y α

/-- A mixture preorder satisfies `MR` if and only if its quotient by indifference does
(`\label{n:quotients}`). -/
theorem quotientMixture_hasMultiRep_iff :
    HasMultiRep M ↔ HasMultiRep (QuotientMixture M) := by
  constructor
  · rintro ⟨U, ⟨u₀, hu₀⟩, hU⟩
    have hinv : ∀ u ∈ U, ∀ x y, (indifferenceSetoid M).r x y → u x = u y :=
      fun u hu x y hxy ↦ le_antisymm ((hU y x).mp hxy.1 u hu) ((hU x y).mp hxy.2 u hu)
    refine ⟨{v : MixtureHom (QuotientMixture M) ℝ | ∃ u ∈ U, ∀ x, v (quotientMixtureMk M x) = u x},
      ⟨liftQuotientHom u₀ (hinv u₀ hu₀), ⟨u₀, hu₀, fun _ ↦ rfl⟩⟩, fun a b ↦ ?_⟩
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        change y ≤ x ↔ _
        rw [hU x y]
        constructor
        · rintro hxy v ⟨u, hu, huv⟩
          change v (quotientMixtureMk M y) ≤ v (quotientMixtureMk M x)
          rw [huv x, huv y]
          exact hxy u hu
        · intro hv u hu
          exact hv (liftQuotientHom u (hinv u hu)) ⟨u, hu, fun _ ↦ rfl⟩
  · rintro ⟨U', ⟨v₀, hv₀⟩, hU'⟩
    refine ⟨(fun v : MixtureHom (QuotientMixture M) ℝ ↦ v.comp (quotientMixtureMk M)) '' U',
      ⟨v₀.comp (quotientMixtureMk M), v₀, hv₀, rfl⟩, fun x y ↦ ?_⟩
    rw [← quotientMixtureMk_le_iff (M := M) y x,
      hU' (quotientMixtureMk M x) (quotientMixtureMk M y)]
    simp
    rfl

end QuotientThm

end Papers.arxiv_2102_06898
