module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Stability.HilbertMumford
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2102_02686.RationalConeMinimization

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Stratifications, Diagonalizable Actions, and Limit Cones

This module formalizes under standard Lean axioms Sections 1 and 3.1 (together with the
stratification and variation definitions from Section 3.3, Definitions 3.10–3.11) of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- `Papers.«arxiv-2102.02686».Stratification`, `Papers.«arxiv-2102.02686».ZariskiStratification`,
  `Papers.«arxiv-2102.02686».Stratification.PreservesStrata`,
  `Papers.«arxiv-2102.02686».Stratification.Equivalent`,
  `Papers.«arxiv-2102.02686».Stratification.HasTypeOneVariation`,
  `Papers.«arxiv-2102.02686».Stratification.HasTypeTwoVariation`.
- `Papers.«arxiv-2102.02686».isClosed_of_isClosed_affineZariski`,
  `Papers.«arxiv-2102.02686».isOpen_of_isOpen_affineZariski`,
  `Papers.«arxiv-2102.02686».isLocallyClosed_of_isLocallyClosed_affineZariski`,
  `Papers.«arxiv-2102.02686».closure_subset_closure_affineZariski`.
- `Papers.«arxiv-2102.02686».DiagGroupPoints`, `Papers.«arxiv-2102.02686».DiagCochar`,
  `Papers.«arxiv-2102.02686».diagPairing`, `Papers.«arxiv-2102.02686».evalWeightHom`,
  `Papers.«arxiv-2102.02686».evalDiagCochar`, `Papers.«arxiv-2102.02686».diagSmul`,
  `Papers.«arxiv-2102.02686».diagPolySmul`, `Papers.«arxiv-2102.02686».monomialWeight`,
  `Papers.«arxiv-2102.02686».diagCoactionAlgHom`, `Papers.«arxiv-2102.02686».evalDiagGroupAlgHom`,
  `Papers.«arxiv-2102.02686».eval_diagPolySmul`,
  `Papers.«arxiv-2102.02686».eval_diagCoactionAlgHom`.
- `Papers.«arxiv-2102.02686».torusCocharEquiv`, `Papers.«arxiv-2102.02686».torusCharEquivDual`,
  `Papers.«arxiv-2102.02686».torusCocharLinearEquivDual`,
  `Papers.«arxiv-2102.02686».diagCochar_module_free`,
  `Papers.«arxiv-2102.02686».diagCochar_module_finite`,
  `Papers.«arxiv-2102.02686».ratDiagPairingEquivDualLeft`,
  `Papers.«arxiv-2102.02686».ratDiagPairingEquivDualRight`,
  `Papers.«arxiv-2102.02686».realDiagPairingEquivDualLeft`,
  `Papers.«arxiv-2102.02686».realDiagPairingEquivDualRight`,
  `Papers.«arxiv-2102.02686».exists_integralLattice_inner_int`.
- `Papers.«arxiv-2102.02686».pointState`, `Papers.«arxiv-2102.02686».stateCone`,
  `Papers.«arxiv-2102.02686».pointCone`, `Papers.«arxiv-2102.02686».limitSubspace`,
  `Papers.«arxiv-2102.02686».limitSubmodule`, `Papers.«arxiv-2102.02686».limitCocharSet`,
  `Papers.«arxiv-2102.02686».exists_polynomial_eval_eq_diagSmul_iff_mem_limitSubspace`,
  `Papers.«arxiv-2102.02686».exists_tendsto_nhdsWithin_iff_mem_limitSubspace`,
  `Papers.«arxiv-2102.02686».exists_tendsto_evalDiagCochar_iff_mem_limitSubspace`,
  `Papers.«arxiv-2102.02686».preimage_pointCone_eq_limitCocharSet`,
  `Papers.«arxiv-2102.02686».hull_image_limitCocharSet_eq_pointCone`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 1 & Section 3.3, Definition 3.10 (`\label{strat_def}`), Definition 3.11
  (`\label{two_types_of_variation_def}`): `Stratification`, `ZariskiStratification`,
  `Stratification.PreservesStrata`, `Stratification.Equivalent`,
  `Stratification.HasTypeOneVariation`, `Stratification.HasTypeTwoVariation`.
- Section 3.1 (`\label{Notations and conventions}`), Remark 3.1 (`\label{OPSforTori}`), Lemma 3.7
  (`\label{torusLP}`): `DiagGroupPoints`, `DiagCochar`, `diagPairing`, `evalDiagCochar`,
  `torusCocharEquiv`, `torusCharEquivDual`, `torusCocharLinearEquivDual`,
  `diagCochar_module_free`, `diagCochar_module_finite`, `ratDiagPairingEquivDualLeft`,
  `ratDiagPairingEquivDualRight`, `realDiagPairingEquivDualLeft`, `realDiagPairingEquivDualRight`,
  `exists_integralLattice_inner_int`, `pointState`, `stateCone`, `pointCone`, `limitSubspace`,
  `limitCocharSet`, `preimage_pointCone_eq_limitCocharSet`,
  `hull_image_limitCocharSet_eq_pointCone`.

## Formalization notes

None.
-/

@[expose] public section

open Function Set Filter Topology Multiplicative
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Topological Stratifications, Zariski Stratifications, and Variations -/

/-- Canonical `PartialOrder` associated to a strict partial order `r`. -/
@[instance_reducible]
def partialOrderOfStrictOrder {𝒜 : Type*} (r : 𝒜 → 𝒜 → Prop) (hr : IsStrictOrder 𝒜 r) :
    PartialOrder 𝒜 where
  le a b := r a b ∨ a = b
  lt := r
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (hr.trans a b c hab hbc)
      · exact Or.inl hab
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact False.elim (hr.irrefl a (hr.trans a b a hab hba))
      · rfl
    · rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (hba | rfl)
      · exact hr.irrefl a (hr.trans a b a hab hba)
      · exact hr.irrefl _ hab
    · rintro ⟨hab | rfl, hnot⟩
      · exact hab
      · exact False.elim (hnot (Or.inr rfl))

/-- A finite locally closed stratification of a topological space $Y$ indexed by $\mathcal{A}$,
equipped with a partial order whose strict part satisfies
$(\overline{Y_{a'}} \setminus Y_{a'}) \cap Y_a \neq \emptyset \Rightarrow a' < a$. -/
structure Stratification (Y : Type*) [TopologicalSpace Y] (𝒜 : Type*) where
  /-- Finiteness of the stratum index type. -/
  finite_index : Finite 𝒜
  /-- The stratum subset $Y_a \subseteq Y$ associated to each index $a \in \mathcal{A}$. -/
  stratum : 𝒜 → Set Y
  /-- Partial order on the index type $\mathcal{A}$ whose strict part is the stratum order. -/
  order : PartialOrder 𝒜
  /-- Every stratum $Y_a$ is locally closed in $Y$. -/
  isLocallyClosed_stratum : ∀ a : 𝒜, IsLocallyClosed (stratum a)
  /-- Distinct indices correspond to disjoint strata. -/
  pairwise_disjoint : Pairwise (Disjoint on stratum)
  /-- The strata cover $Y$. -/
  iUnion_stratum : (⋃ a : 𝒜, stratum a) = Set.univ
  /-- Boundary incidence condition: if $(\overline{Y_{a'}} \setminus Y_{a'}) \cap Y_a$ is
  nonempty, then $a' < a$. -/
  boundary_inter_nonempty_imp_lt :
    ∀ a a' : 𝒜, ((closure (stratum a') \ stratum a') ∩ stratum a).Nonempty → order.lt a' a

/-- A stratification of affine space $\mathbb{C}^\iota$ in the classical affine Zariski topology. -/
abbrev ZariskiStratification (ι : Type*) (𝒜 : Type*) : Type _ :=
  @Stratification (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) 𝒜

namespace Stratification

section General

variable {Y : Type*} [TopologicalSpace Y] {𝒜 ℬ 𝒞 : Type*}

/-- The strict partial order on the index type $\mathcal{A}$ of a stratification. -/
def lt (S : Stratification Y 𝒜) : 𝒜 → 𝒜 → Prop :=
  S.order.lt

theorem isStrictOrder (S : Stratification Y 𝒜) : IsStrictOrder 𝒜 S.lt :=
  let _ : PartialOrder 𝒜 := S.order
  { irrefl := fun a ↦ _root_.lt_irrefl a
    trans := fun _ _ _ ↦ _root_.lt_trans }

theorem lt_irrefl (S : Stratification Y 𝒜) (a : 𝒜) : ¬ S.lt a a :=
  S.isStrictOrder.irrefl a

theorem lt_trans {S : Stratification Y 𝒜} {a b c : 𝒜} (hab : S.lt a b) (hbc : S.lt b c) :
    S.lt a c :=
  S.isStrictOrder.trans a b c hab hbc

theorem lt_asymm {S : Stratification Y 𝒜} {a b : 𝒜} (hab : S.lt a b) : ¬ S.lt b a :=
  fun hba ↦ S.lt_irrefl a (S.lt_trans hab hba)

theorem disjoint_stratum (S : Stratification Y 𝒜) {a a' : 𝒜} (h : a ≠ a') :
    Disjoint (S.stratum a) (S.stratum a') :=
  S.pairwise_disjoint h

theorem eq_of_mem_stratum (S : Stratification Y 𝒜) {a a' : 𝒜} {y : Y}
    (ha : y ∈ S.stratum a) (ha' : y ∈ S.stratum a') : a = a' := by
  by_contra hne
  exact Set.disjoint_left.mp (S.disjoint_stratum hne) ha ha'

theorem existsUnique_mem_stratum (S : Stratification Y 𝒜) (y : Y) :
    ∃! a : 𝒜, y ∈ S.stratum a := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (S.iUnion_stratum.symm ▸ Set.mem_univ y)
  exact ⟨a, ha, fun a' ha' ↦ S.eq_of_mem_stratum ha' ha⟩

theorem boundary_inter_eq_closure_inter_of_ne (S : Stratification Y 𝒜) {a a' : 𝒜} (h : a ≠ a') :
    (closure (S.stratum a') \ S.stratum a') ∩ S.stratum a =
      closure (S.stratum a') ∩ S.stratum a := by
  ext y
  exact ⟨fun ⟨⟨hyc, _⟩, hya⟩ ↦ ⟨hyc, hya⟩,
    fun ⟨hyc, hya⟩ ↦ ⟨⟨hyc, Set.disjoint_left.mp (S.disjoint_stratum h) hya⟩, hya⟩⟩

theorem closure_inter_nonempty_imp_lt_of_ne (S : Stratification Y 𝒜) {a a' : 𝒜} (hne : a ≠ a')
    (h : (closure (S.stratum a') ∩ S.stratum a).Nonempty) : S.lt a' a := by
  rw [← S.boundary_inter_eq_closure_inter_of_ne hne] at h
  exact S.boundary_inter_nonempty_imp_lt a a' h

/-- A bijection $\Phi : \mathcal{A} \simeq \mathcal{B}$ preserves strata if
$Y_{\Phi(a)} = Y_a$ for every $a \in \mathcal{A}$. -/
def PreservesStrata (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) (Φ : 𝒜 ≃ ℬ) : Prop :=
  ∀ a : 𝒜, S₂.stratum (Φ a) = S₁.stratum a

theorem preservesStrata_def (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) (Φ : 𝒜 ≃ ℬ) :
    S₁.PreservesStrata S₂ Φ = ∀ a : 𝒜, S₂.stratum (Φ a) = S₁.stratum a := rfl

@[simp, grind =]
theorem preservesStrata_iff {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ} {Φ : 𝒜 ≃ ℬ} :
    S₁.PreservesStrata S₂ Φ ↔ ∀ a : 𝒜, S₂.stratum (Φ a) = S₁.stratum a := Iff.rfl

/-- Two stratifications of $Y$ are equivalent if there exists a bijection preserving both strata
and the strict partial order. -/
def Equivalent (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) : Prop :=
  ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ ∧ ∀ a a' : 𝒜, S₂.lt (Φ a') (Φ a) ↔ S₁.lt a' a

theorem equivalent_def (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) :
    S₁.Equivalent S₂ =
      ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ ∧ ∀ a a' : 𝒜, S₂.lt (Φ a') (Φ a) ↔ S₁.lt a' a := rfl

@[grind =]
theorem equivalent_iff {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ} :
    S₁.Equivalent S₂ ↔
      ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ ∧ ∀ a a' : 𝒜, S₂.lt (Φ a') (Φ a) ↔ S₁.lt a' a :=
  Iff.rfl

/-- Two stratifications undergo a type one variation if no bijection preserves strata. -/
def HasTypeOneVariation (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) : Prop :=
  ¬ ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ

theorem hasTypeOneVariation_def (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) :
    S₁.HasTypeOneVariation S₂ = ¬ ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ := rfl

@[simp, grind =]
theorem hasTypeOneVariation_iff {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ} :
    S₁.HasTypeOneVariation S₂ ↔ ¬ ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ := Iff.rfl

/-- Two stratifications undergo a type two variation if there exists a strata-preserving bijection
yet the stratifications are not equivalent. -/
def HasTypeTwoVariation (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) : Prop :=
  (∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ) ∧ ¬ S₁.Equivalent S₂

theorem hasTypeTwoVariation_def (S₁ : Stratification Y 𝒜) (S₂ : Stratification Y ℬ) :
    S₁.HasTypeTwoVariation S₂ = ((∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ) ∧ ¬ S₁.Equivalent S₂) :=
  rfl

@[grind =]
theorem hasTypeTwoVariation_iff {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ} :
    S₁.HasTypeTwoVariation S₂ ↔ (∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ) ∧ ¬ S₁.Equivalent S₂ :=
  Iff.rfl

theorem Equivalent.refl (S : Stratification Y 𝒜) : S.Equivalent S :=
  ⟨Equiv.refl 𝒜, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

theorem PreservesStrata.symm {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ} {Φ : 𝒜 ≃ ℬ}
    (h : S₁.PreservesStrata S₂ Φ) : S₂.PreservesStrata S₁ Φ.symm :=
  fun b ↦ by simpa using (h (Φ.symm b)).symm

theorem PreservesStrata.trans {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    {S₃ : Stratification Y 𝒞} {Φ₁ : 𝒜 ≃ ℬ} {Φ₂ : ℬ ≃ 𝒞}
    (h₁ : S₁.PreservesStrata S₂ Φ₁) (h₂ : S₂.PreservesStrata S₃ Φ₂) :
    S₁.PreservesStrata S₃ (Φ₁.trans Φ₂) :=
  fun a ↦ (h₂ (Φ₁ a)).trans (h₁ a)

theorem Equivalent.symm {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    (h : S₁.Equivalent S₂) : S₂.Equivalent S₁ := by
  obtain ⟨Φ, hstr, hord⟩ := h
  exact ⟨Φ.symm, hstr.symm, fun b b' ↦ by simpa using (hord (Φ.symm b) (Φ.symm b')).symm⟩

theorem Equivalent.trans {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    {S₃ : Stratification Y 𝒞} (h₁ : S₁.Equivalent S₂) (h₂ : S₂.Equivalent S₃) :
    S₁.Equivalent S₃ := by
  obtain ⟨Φ₁, hstr₁, hord₁⟩ := h₁
  obtain ⟨Φ₂, hstr₂, hord₂⟩ := h₂
  exact ⟨Φ₁.trans Φ₂, hstr₁.trans hstr₂, fun a a' ↦ (hord₂ (Φ₁ a) (Φ₁ a')).trans (hord₁ a a')⟩

theorem HasTypeOneVariation.symm {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    (h : S₁.HasTypeOneVariation S₂) : S₂.HasTypeOneVariation S₁ :=
  fun ⟨Φ, hΦ⟩ ↦ h ⟨Φ.symm, hΦ.symm⟩

theorem HasTypeTwoVariation.symm {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    (h : S₁.HasTypeTwoVariation S₂) : S₂.HasTypeTwoVariation S₁ := by
  obtain ⟨⟨Φ, hΦ⟩, hneq⟩ := h
  exact ⟨⟨Φ.symm, hΦ.symm⟩, fun heq ↦ hneq heq.symm⟩

theorem not_hasTypeOneVariation_of_equivalent {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    (h : S₁.Equivalent S₂) : ¬ S₁.HasTypeOneVariation S₂ :=
  let ⟨Φ, hΦ, _⟩ := h; fun h₁ ↦ h₁ ⟨Φ, hΦ⟩

theorem not_hasTypeTwoVariation_of_equivalent {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    (h : S₁.Equivalent S₂) : ¬ S₁.HasTypeTwoVariation S₂ :=
  fun h₂ ↦ h₂.2 h

theorem not_hasTypeTwoVariation_of_hasTypeOneVariation {S₁ : Stratification Y 𝒜}
    {S₂ : Stratification Y ℬ} (h : S₁.HasTypeOneVariation S₂) : ¬ S₁.HasTypeTwoVariation S₂ :=
  fun h₂ ↦ h h₂.1

/-- Exact three-way trichotomy between equivalence, type one variation, and type two variation. -/
theorem equivalent_or_hasTypeOneVariation_or_hasTypeTwoVariation (S₁ : Stratification Y 𝒜)
    (S₂ : Stratification Y ℬ) :
    S₁.Equivalent S₂ ∨ S₁.HasTypeOneVariation S₂ ∨ S₁.HasTypeTwoVariation S₂ := by
  classical
  by_cases hΦ : ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ
  · exact if heq : S₁.Equivalent S₂ then Or.inl heq else Or.inr (Or.inr ⟨hΦ, heq⟩)
  · exact Or.inr (Or.inl hΦ)

/-- When at most one index of `S₁` has empty stratum, any strata-preserving bijection is unique. -/
theorem preservesStrata_eq_of_subsingleton_empty {S₁ : Stratification Y 𝒜}
    {S₂ : Stratification Y ℬ}
    (hempty : ∀ a₁ a₂ : 𝒜, S₁.stratum a₁ = ∅ → S₁.stratum a₂ = ∅ → a₁ = a₂)
    {Φ₁ Φ₂ : 𝒜 ≃ ℬ} (h₁ : S₁.PreservesStrata S₂ Φ₁) (h₂ : S₁.PreservesStrata S₂ Φ₂) :
    Φ₁ = Φ₂ := by
  ext a
  rcases (S₁.stratum a).eq_empty_or_nonempty with ha0 | ⟨y, hy⟩
  · have ha' : S₁.stratum (Φ₁.symm (Φ₂ a)) = ∅ := by
      rw [← h₁ (Φ₁.symm (Φ₂ a)), Φ₁.apply_symm_apply, h₂ a, ha0]
    exact Φ₁.eq_symm_apply.mp (hempty a (Φ₁.symm (Φ₂ a)) ha0 ha')
  · exact S₂.eq_of_mem_stratum (h₁ a ▸ hy) (h₂ a ▸ hy)

/-- When all strata of `S₁` are nonempty, any strata-preserving bijection is unique. -/
theorem preservesStrata_eq_of_nonempty {S₁ : Stratification Y 𝒜} {S₂ : Stratification Y ℬ}
    (hne : ∀ a : 𝒜, (S₁.stratum a).Nonempty) {Φ₁ Φ₂ : 𝒜 ≃ ℬ}
    (h₁ : S₁.PreservesStrata S₂ Φ₁) (h₂ : S₁.PreservesStrata S₂ Φ₂) : Φ₁ = Φ₂ :=
  preservesStrata_eq_of_subsingleton_empty
    (fun a₁ _ h0 _ ↦ False.elim ((Set.nonempty_iff_ne_empty.mp (hne a₁)) h0)) h₁ h₂

/-- When at most one index of `S₁` has empty stratum, `HasTypeTwoVariation` holds iff some
strata-preserving bijection fails to preserve order. -/
theorem hasTypeTwoVariation_iff_exists_not_order_of_subsingleton_empty {S₁ : Stratification Y 𝒜}
    {S₂ : Stratification Y ℬ}
    (hempty : ∀ a₁ a₂ : 𝒜, S₁.stratum a₁ = ∅ → S₁.stratum a₂ = ∅ → a₁ = a₂) :
    S₁.HasTypeTwoVariation S₂ ↔
      ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ ∧ ¬ ∀ a a' : 𝒜, S₂.lt (Φ a') (Φ a) ↔ S₁.lt a' a := by
  refine ⟨fun ⟨⟨Φ, hΦ⟩, hneq⟩ ↦ ⟨Φ, hΦ, fun hord ↦ hneq ⟨Φ, hΦ, hord⟩⟩, ?_⟩
  rintro ⟨Φ, hΦ, hnot⟩
  refine ⟨⟨Φ, hΦ⟩, fun ⟨Ψ, hΨ, hord⟩ ↦ hnot ?_⟩
  rwa [preservesStrata_eq_of_subsingleton_empty hempty hΦ hΨ]

/-- When all strata of `S₁` are nonempty, `HasTypeTwoVariation` holds iff some strata-preserving
bijection fails to preserve order. -/
theorem hasTypeTwoVariation_iff_exists_not_order_of_nonempty {S₁ : Stratification Y 𝒜}
    {S₂ : Stratification Y ℬ} (hne : ∀ a : 𝒜, (S₁.stratum a).Nonempty) :
    S₁.HasTypeTwoVariation S₂ ↔
      ∃ Φ : 𝒜 ≃ ℬ, S₁.PreservesStrata S₂ Φ ∧ ¬ ∀ a a' : 𝒜, S₂.lt (Φ a') (Φ a) ↔ S₁.lt a' a :=
  hasTypeTwoVariation_iff_exists_not_order_of_subsingleton_empty
    fun a₁ _ h0 _ ↦ False.elim ((Set.nonempty_iff_ne_empty.mp (hne a₁)) h0)

end General

end Stratification

section ZariskiVsEuclidean

private lemma continuous_mvPolynomial_eval {ι : Type*} (f : MvPolynomial ι ℂ) :
    Continuous fun x : ι → ℂ ↦ MvPolynomial.eval x f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply j)

/-- Every Zariski-closed subset of $\mathbb{C}^\iota$ is closed in the Euclidean topology. -/
theorem isClosed_of_isClosed_affineZariski {ι : Type*} {S : Set (ι → ℂ)}
    (hS : @IsClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) S) : IsClosed S := by
  obtain ⟨I, rfl⟩ := AlgebraicGeometry.isClosed_affineZariski_iff.mp hS
  have heq : MvPolynomial.zeroLocus ℂ I = ⋂ f ∈ I, {x : ι → ℂ | MvPolynomial.eval x f = 0} := by
    ext x; simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_def]
  rw [heq]
  exact isClosed_biInter fun f _ ↦ isClosed_eq (continuous_mvPolynomial_eval f) continuous_const

/-- Every Zariski-open subset of $\mathbb{C}^\iota$ is open in the Euclidean topology. -/
theorem isOpen_of_isOpen_affineZariski {ι : Type*} {U : Set (ι → ℂ)}
    (hU : @IsOpen (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) U) : IsOpen U :=
  isClosed_compl_iff.mp <| isClosed_of_isClosed_affineZariski <|
    @IsOpen.isClosed_compl _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) U hU

/-- Every Zariski-locally-closed subset of $\mathbb{C}^\iota$ is Euclidean-locally-closed. -/
theorem isLocallyClosed_of_isLocallyClosed_affineZariski {ι : Type*} {S : Set (ι → ℂ)}
    (hS : @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) S) :
    IsLocallyClosed S := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  exact ⟨U, Z, isOpen_of_isOpen_affineZariski hU, isClosed_of_isClosed_affineZariski hZ, rfl⟩

/-- The Euclidean closure of any subset of $\mathbb{C}^\iota$ lies in its Zariski closure. -/
theorem closure_subset_closure_affineZariski {ι : Type*} (S : Set (ι → ℂ)) :
    closure S ⊆ @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) S :=
  closure_minimal (@subset_closure _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) S)
    (isClosed_of_isClosed_affineZariski
      (@isClosed_closure _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) S))

end ZariskiVsEuclidean

/-! ### 2. Diagonalizable Group Representation, Pairing, Lattice, Norm, and Limit Cones -/

/-- Complex points $G(\mathbb{C}) = \mathrm{Hom}(A, \mathbb{C}^\times)$ of
$G = \mathrm{Spec}\,\mathbb{C}[A]$. -/
abbrev DiagGroupPoints (A : Type*) [AddCommGroup A] : Type _ := Multiplicative A →* ℂˣ

/-- Group of cocharacters $\boldsymbol{\Gamma}(G) = \mathrm{Hom}_{\mathbb{Z}}(A, \mathbb{Z})$. -/
abbrev DiagCochar (A : Type*) [AddCommGroup A] : Type _ := A →+ ℤ

section DiagActionsAndCoaction

variable {A ι : Type*} [AddCommGroup A]

/-- Canonical pairing $\langle \chi, \lambda \rangle = \lambda(\chi) \in \mathbb{Z}$. -/
def diagPairing (χ : A) (lam : DiagCochar A) : ℤ := lam χ

theorem diagPairing_def (χ : A) (lam : DiagCochar A) : diagPairing χ lam = lam χ := rfl

@[simp, grind =]
theorem diagPairing_apply (χ : A) (lam : DiagCochar A) : diagPairing χ lam = lam χ := rfl

/-- Evaluation at a fixed character $\chi \in A$ as an additive homomorphism on cocharacters. -/
def evalWeightHom (χ : A) : DiagCochar A →+ ℤ where
  toFun lam := diagPairing χ lam
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem evalWeightHom_apply (χ : A) (lam : DiagCochar A) :
    evalWeightHom χ lam = diagPairing χ lam := rfl

/-- Cocharacter evaluation $\lambda(t) \in G(\mathbb{C})$ at $t \in \mathbb{C}^\times$. -/
def evalDiagCochar (lam : DiagCochar A) (t : ℂˣ) : DiagGroupPoints A where
  toFun a := t ^ lam (Multiplicative.toAdd a)
  map_one' := by simp
  map_mul' a₁ a₂ := by rw [toAdd_mul, map_add, zpow_add]

@[simp, grind =]
theorem evalDiagCochar_apply (lam : DiagCochar A) (t : ℂˣ) (χ : A) :
    evalDiagCochar lam t (Multiplicative.ofAdd χ) = t ^ diagPairing χ lam := rfl

/-- Diagonal coordinate action $(g \cdot x)_j = \chi_j(g) \cdot x_j$ on $\mathbb{C}^\iota$. -/
def diagSmul (w : ι → A) (g : DiagGroupPoints A) (x : ι → ℂ) : ι → ℂ :=
  fun j ↦ (g (Multiplicative.ofAdd (w j)) : ℂ) * x j

theorem diagSmul_def (w : ι → A) (g : DiagGroupPoints A) (x : ι → ℂ) :
    diagSmul w g x = fun j ↦ (g (Multiplicative.ofAdd (w j)) : ℂ) * x j := rfl

@[simp, grind =]
theorem diagSmul_apply (w : ι → A) (g : DiagGroupPoints A) (x : ι → ℂ) (j : ι) :
    diagSmul w g x j = (g (Multiplicative.ofAdd (w j)) : ℂ) * x j := rfl

/-- Bundled `DistribMulAction` of `DiagGroupPoints A` on `ι → ℂ` for weights `w`. -/
@[instance_reducible]
def diagAffineAction (w : ι → A) : DistribMulAction (DiagGroupPoints A) (ι → ℂ) where
  smul := diagSmul w
  one_smul x := funext fun j ↦ by
    change ((1 : DiagGroupPoints A) (Multiplicative.ofAdd (w j)) : ℂ) * x j = x j; simp
  mul_smul g₁ g₂ x := funext fun j ↦ by
    change ((g₁ * g₂) (Multiplicative.ofAdd (w j)) : ℂ) * x j =
      (g₁ (Multiplicative.ofAdd (w j)) : ℂ) * ((g₂ (Multiplicative.ofAdd (w j)) : ℂ) * x j)
    simp [mul_assoc]
  smul_zero _ := funext fun _ ↦ mul_zero _
  smul_add _ _ _ := funext fun _ ↦ mul_add _ _ _

/-- Algebra endomorphism of `MvPolynomial ι ℂ` induced by $g \in G(\mathbb{C})$. -/
noncomputable def diagPolyActionAlgHom (w : ι → A) (g : DiagGroupPoints A) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval fun j : ι ↦
    MvPolynomial.C (g (Multiplicative.ofAdd (w j)) : ℂ) * MvPolynomial.X j

/-- Action of $g \in G(\mathbb{C})$ on polynomials $f \in \mathbb{C}[x_j]$. -/
noncomputable def diagPolySmul (w : ι → A) (g : DiagGroupPoints A) (f : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  diagPolyActionAlgHom w g f

/-- Bundled `MulSemiringAction` of `DiagGroupPoints A` on `MvPolynomial ι ℂ` for weights `w`. -/
@[instance_reducible]
noncomputable def diagPolyAction (w : ι → A) :
    MulSemiringAction (DiagGroupPoints A) (MvPolynomial ι ℂ) where
  smul := diagPolySmul w
  one_smul f := by
    change diagPolyActionAlgHom w 1 f = f
    have hid : diagPolyActionAlgHom w 1 = AlgHom.id ℂ (MvPolynomial ι ℂ) :=
      MvPolynomial.algHom_ext fun j ↦ by
        simp [diagPolyActionAlgHom]
    exact DFunLike.congr_fun hid f
  mul_smul g₁ g₂ f := by
    change diagPolyActionAlgHom w (g₁ * g₂) f =
      diagPolyActionAlgHom w g₁ (diagPolyActionAlgHom w g₂ f)
    have hmul : (diagPolyActionAlgHom w g₁).comp (diagPolyActionAlgHom w g₂) =
        diagPolyActionAlgHom w (g₁ * g₂) :=
      MvPolynomial.algHom_ext fun j ↦ by
        simp only [AlgHom.comp_apply, map_mul, diagPolyActionAlgHom, MvPolynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, MvPolynomial.aeval_X,
          MonoidHom.mul_apply, Units.val_mul]
        ring
    exact (DFunLike.congr_fun hmul f).symm
  smul_zero g := map_zero (diagPolyActionAlgHom w g)
  smul_add g := map_add (diagPolyActionAlgHom w g)
  smul_one g := map_one (diagPolyActionAlgHom w g)
  smul_mul g := map_mul (diagPolyActionAlgHom w g)

@[simp, grind =]
theorem diagPolySmul_X (w : ι → A) (g : DiagGroupPoints A) (j : ι) :
    diagPolySmul w g (MvPolynomial.X j) =
      MvPolynomial.C (g (Multiplicative.ofAdd (w j)) : ℂ) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ j

/-- Total character weight $\sum_{j \in m.\mathrm{support}} m_j w_j \in A$ of a monomial $X^m$. -/
def monomialWeight (w : ι → A) (m : ι →₀ ℕ) : A := m.sum fun j k ↦ k • w j

theorem monomialWeight_def (w : ι → A) (m : ι →₀ ℕ) :
    monomialWeight w m = m.sum fun j k ↦ k • w j := rfl

@[simp]
theorem monomialWeight_zero (w : ι → A) : monomialWeight w 0 = 0 := Finsupp.sum_zero_index

theorem monomialWeight_add (w : ι → A) (m₁ m₂ : ι →₀ ℕ) :
    monomialWeight w (m₁ + m₂) = monomialWeight w m₁ + monomialWeight w m₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)

@[simp]
theorem monomialWeight_single (w : ι → A) (j : ι) (k : ℕ) :
    monomialWeight w (Finsupp.single j k) = k • w j :=
  Finsupp.sum_single_index (zero_nsmul _)

theorem monomialWeight_eq_sum [Fintype ι] (w : ι → A) (m : ι →₀ ℕ) :
    monomialWeight w m = ∑ j : ι, m j • w j :=
  Finsupp.sum_fintype m (fun j k ↦ k • w j) fun _ ↦ zero_nsmul _

/-- Hopf algebra coaction $\hat{\sigma} : \mathbb{C}[X] \to \mathbb{C}[G] \otimes_{\mathbb{C}}
\mathbb{C}[X]$ sending $X_j \mapsto e^{w(j)} \otimes X_j$. -/
noncomputable def diagCoactionAlgHom (w : ι → A) :
    MvPolynomial ι ℂ →ₐ[ℂ]
      TensorProduct ℂ (MonoidAlgebra ℂ (Multiplicative A)) (MvPolynomial ι ℂ) :=
  MvPolynomial.aeval fun j : ι ↦
    TensorProduct.tmul ℂ (MonoidAlgebra.single (Multiplicative.ofAdd (w j)) 1) (MvPolynomial.X j)

@[simp, grind =]
theorem diagCoactionAlgHom_X (w : ι → A) (j : ι) :
    diagCoactionAlgHom w (MvPolynomial.X j) =
      TensorProduct.tmul ℂ (MonoidAlgebra.single (Multiplicative.ofAdd (w j)) 1)
        (MvPolynomial.X j) :=
  MvPolynomial.aeval_X _ j

private theorem diagCoactionAlgHom_monomial_one (w : ι → A) (m : ι →₀ ℕ) :
    diagCoactionAlgHom w (MvPolynomial.monomial m 1) =
      TensorProduct.tmul ℂ (MonoidAlgebra.single (Multiplicative.ofAdd (monomialWeight w m)) 1)
        (MvPolynomial.monomial m 1) := by
  induction m using Finsupp.induction_linear with
  | zero =>
    have h0 : MvPolynomial.monomial (0 : ι →₀ ℕ) (1 : ℂ) = 1 := rfl
    rw [h0, map_one, monomialWeight_zero, ofAdd_zero, ← MonoidAlgebra.one_def]; rfl
  | add a₁ a₂ ha₁ ha₂ =>
    have hmul : MvPolynomial.monomial (a₁ + a₂) (1 : ℂ) =
        MvPolynomial.monomial a₁ 1 * MvPolynomial.monomial a₂ 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, map_mul, ha₁, ha₂, Algebra.TensorProduct.tmul_mul_tmul,
      MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add, ← monomialWeight_add]
  | single j k =>
    induction k with
    | zero =>
      simp only [Finsupp.single_zero]
      have h0 : MvPolynomial.monomial (0 : ι →₀ ℕ) (1 : ℂ) = 1 := rfl
      rw [h0, map_one, monomialWeight_zero, ofAdd_zero, ← MonoidAlgebra.one_def]; rfl
    | succ k ih =>
      have hsucc : Finsupp.single j (k + 1) = Finsupp.single j k + Finsupp.single j 1 :=
        Finsupp.single_add j k 1
      have hmul : MvPolynomial.monomial (Finsupp.single j k + Finsupp.single j 1) (1 : ℂ) =
          MvPolynomial.monomial (Finsupp.single j k) 1 * MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hsucc, hmul, map_mul, ih, diagCoactionAlgHom_X, Algebra.TensorProduct.tmul_mul_tmul,
        MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add, monomialWeight_add,
        monomialWeight_single, monomialWeight_single, one_nsmul]

@[simp, grind =]
theorem diagCoactionAlgHom_monomial (w : ι → A) (m : ι →₀ ℕ) (c : ℂ) :
    diagCoactionAlgHom w (MvPolynomial.monomial m c) =
      TensorProduct.tmul ℂ (MonoidAlgebra.single (Multiplicative.ofAdd (monomialWeight w m)) 1)
        (MvPolynomial.monomial m c) := by
  have hc : MvPolynomial.monomial m c = c • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul, diagCoactionAlgHom_monomial_one, TensorProduct.tmul_smul]

/-- Coordinate-ring evaluation homomorphism $\mathbb{C}[G] \to \mathbb{C}$ attached to $g$. -/
noncomputable def evalDiagGroupAlgHom (g : DiagGroupPoints A) :
    MonoidAlgebra ℂ (Multiplicative A) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ ℂ) ((Units.coeHom ℂ).comp g) fun _ _ ↦ mul_comm _ _

@[simp]
theorem evalDiagGroupAlgHom_single (g : DiagGroupPoints A) (a : Multiplicative A) (c : ℂ) :
    evalDiagGroupAlgHom g (MonoidAlgebra.single a c) = c * (g a : ℂ) := by
  simp [evalDiagGroupAlgHom]

private theorem diagPolyActionAlgHom_eq_lift_coaction (w : ι → A) (g : DiagGroupPoints A) :
    diagPolyActionAlgHom w g =
      (Algebra.TensorProduct.lift ((Algebra.ofId ℂ (MvPolynomial ι ℂ)).comp (evalDiagGroupAlgHom g))
        (AlgHom.id ℂ _) (fun _ _ ↦ Commute.all _ _)).comp (diagCoactionAlgHom w) :=
  MvPolynomial.algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, diagCoactionAlgHom_X, diagPolyActionAlgHom, MvPolynomial.aeval_X]
    rw [Algebra.TensorProduct.lift_tmul]
    simp

@[simp, grind =]
theorem diagPolySmul_monomial (w : ι → A) (g : DiagGroupPoints A) (m : ι →₀ ℕ) (c : ℂ) :
    diagPolySmul w g (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m ((g (Multiplicative.ofAdd (monomialWeight w m)) : ℂ) * c) := by
  change diagPolyActionAlgHom w g (MvPolynomial.monomial m c) = _
  rw [diagPolyActionAlgHom_eq_lift_coaction, AlgHom.comp_apply, diagCoactionAlgHom_monomial,
    Algebra.TensorProduct.lift_tmul]
  simp only [AlgHom.comp_apply, evalDiagGroupAlgHom_single, one_mul, AlgHom.id_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
  rw [MvPolynomial.C_mul_monomial]

theorem eval_diagPolySmul (w : ι → A) (g : DiagGroupPoints A) (x : ι → ℂ)
    (f : MvPolynomial ι ℂ) :
    MvPolynomial.eval x (diagPolySmul w g f) = MvPolynomial.eval (diagSmul w g x) f := by
  change (MvPolynomial.aeval x).comp (diagPolyActionAlgHom w g) f =
    MvPolynomial.aeval (diagSmul w g x) f
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun j ↦ by simp [diagPolyActionAlgHom]) f

theorem eval_diagCoactionAlgHom (w : ι → A) (g : DiagGroupPoints A) (x : ι → ℂ)
    (f : MvPolynomial ι ℂ) :
    Algebra.TensorProduct.lift (evalDiagGroupAlgHom g) (MvPolynomial.aeval x)
      (fun _ _ ↦ Commute.all _ _) (diagCoactionAlgHom w f) =
        MvPolynomial.eval (diagSmul w g x) f := by
  change ((Algebra.TensorProduct.lift (evalDiagGroupAlgHom g) (MvPolynomial.aeval x)
    fun _ _ ↦ Commute.all _ _).comp (diagCoactionAlgHom w)) f =
      MvPolynomial.aeval (diagSmul w g x) f
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun j ↦ by
    simp only [AlgHom.comp_apply, diagCoactionAlgHom_X, MvPolynomial.aeval_X, diagSmul_apply]
    rw [Algebra.TensorProduct.lift_tmul]
    simp) f

end DiagActionsAndCoaction

/-! #### Torus and Diagonalizable Cocharacter Pairings and Integral Norms -/

section TorusAndDiagonalizableStructure

/-- Standard isomorphism $\boldsymbol{\Gamma}((\mathbb{G}_m)^r) \simeq_+ \mathbb{Z}^r$. -/
def torusCocharEquiv (r : ℕ) : DiagCochar (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun lam j := lam (Pi.single j 1)
  invFun b :=
    { toFun := fun a ↦ ∑ j : Fin r, a j * b j
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by simp [add_mul, Finset.sum_add_distrib] }
  left_inv lam := by
    apply DFunLike.ext; intro x
    change ∑ j : Fin r, x j * lam (Pi.single j 1) = lam x
    have hx : x = ∑ j : Fin r, x j • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    conv_rhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, smul_eq_mul]
  right_inv b := by ext j; simp [Pi.single_apply]
  map_add' _ _ := rfl

@[grind =]
theorem diagPairing_torusCocharEquiv_symm {r : ℕ} (a b : Fin r → ℤ) :
    diagPairing a ((torusCocharEquiv r).symm b) = ∑ j : Fin r, a j * b j := rfl

theorem diagPairing_eq_sum_mul_torusCocharEquiv {r : ℕ} (a : Fin r → ℤ)
    (lam : DiagCochar (Fin r → ℤ)) :
    diagPairing a lam = ∑ j : Fin r, a j * torusCocharEquiv r lam j := by
  conv_lhs => rw [← (torusCocharEquiv r).symm_apply_apply lam]
  rfl

/-- Perfect $\mathbb{Z}$-pairing equivalence $\mathbb{Z}^r \simeq_{\mathbb{Z}}
\mathrm{Hom}_{\mathbb{Z}}(\boldsymbol{\Gamma}((\mathbb{G}_m)^r), \mathbb{Z})$. -/
def torusCharEquivDual (r : ℕ) :
    (Fin r → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (DiagCochar (Fin r → ℤ)) where
  toFun a := (evalWeightHom a).toIntLinearMap
  map_add' a₁ a₂ := by ext lam; simp [evalWeightHom, diagPairing]
  map_smul' c a := by
    ext lam
    change diagPairing (c • a) lam = c * diagPairing a lam
    simpa [diagPairing] using map_zsmul lam c a
  invFun φ j := φ ((torusCocharEquiv r).symm (Pi.single j 1))
  left_inv a := by
    ext j
    change diagPairing a ((torusCocharEquiv r).symm (Pi.single j 1)) = a j
    rw [diagPairing_torusCocharEquiv_symm]
    simp [Pi.single_apply]
  right_inv φ := by
    ext lam
    have hlam : lam = ∑ j : Fin r,
        torusCocharEquiv r lam j • (torusCocharEquiv r).symm (Pi.single j 1) := by
      apply (torusCocharEquiv r).injective
      ext k
      rw [map_sum]
      simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, smul_eq_mul,
        AddEquiv.apply_symm_apply, Pi.single_apply]
      simp
    change diagPairing (fun j ↦ φ ((torusCocharEquiv r).symm (Pi.single j 1))) lam = φ lam
    conv_rhs => rw [hlam]
    rw [diagPairing_eq_sum_mul_torusCocharEquiv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Perfect $\mathbb{Z}$-pairing equivalence $\boldsymbol{\Gamma}((\mathbb{G}_m)^r)
\simeq_{\mathbb{Z}} \mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}^r, \mathbb{Z})$. -/
def torusCocharLinearEquivDual (r : ℕ) :
    DiagCochar (Fin r → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (Fin r → ℤ) :=
  addMonoidHomLequivInt ℤ

/-- The $\mathbb{Z}$-torsion submodule of an abelian group $A$. -/
def zTorsionSubmodule (A : Type*) [AddCommGroup A] : Submodule ℤ A where
  carrier := {a : A | ∃ n : ℕ, 0 < n ∧ n • a = 0}
  zero_mem' := ⟨1, one_pos, smul_zero 1⟩
  add_mem' := by
    rintro a₁ a₂ ⟨n₁, hn₁, h₁⟩ ⟨n₂, hn₂, h₂⟩
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    have h1' : (n₁ * n₂) • a₁ = 0 := by rw [mul_comm n₁ n₂, mul_nsmul', h₁, smul_zero]
    have h2' : (n₁ * n₂) • a₂ = 0 := by rw [mul_nsmul', h₂, smul_zero]
    rw [smul_add, h1', h2', add_zero]
  smul_mem' := by
    rintro c a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [← natCast_zsmul, smul_comm, natCast_zsmul, ha, smul_zero]⟩

theorem isTorsionFree_quotient_zTorsionSubmodule (A : Type*) [AddCommGroup A] :
    Module.IsTorsionFree ℤ (A ⧸ zTorsionSubmodule A) := by
  refine ⟨fun c hc x y hxy ↦ sub_eq_zero.mp ?_⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    subst h0; have : (1 : ℤ) = 0 := hc.left (by simp); omega
  have hcz : c • (x - y) = 0 := by rw [smul_sub, sub_eq_zero.mpr hxy]
  induction hxy' : x - y using Submodule.Quotient.induction_on with | _ a =>
  rw [hxy', ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcz
  obtain ⟨m, hm_pos, hma⟩ := hcz
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨m * c.natAbs, Nat.mul_pos hm_pos (Int.natAbs_pos.mpr hc_ne), ?_⟩
  rw [mul_comm m c.natAbs, mul_nsmul', ← natCast_zsmul]
  have hcm : c • m • a = 0 := by
    have : m • c • a = c • m • a := by rw [← natCast_zsmul, smul_comm, natCast_zsmul]
    exact this ▸ hma
  rcases Int.natAbs_eq c with hpos | hneg
  · rwa [← hpos]
  · have hneg' : (c.natAbs : ℤ) = -c := by omega
    rw [hneg', neg_zsmul, hcm, neg_zero]

/-- Canonical $\mathbb{Z}$-linear equivalence between cocharacters of $A$ and homomorphisms from
the torsion-free quotient $A / A_{\mathrm{tors}}$ to $\mathbb{Z}$. -/
def diagCocharQuotEquiv (A : Type*) [AddCommGroup A] :
    DiagCochar A ≃ₗ[ℤ] ((A ⧸ zTorsionSubmodule A) →+ ℤ) where
  toFun lam :=
    (zTorsionSubmodule A).liftQ lam.toIntLinearMap
      (fun a ⟨n, hn, ha⟩ ↦ by
        have h0 : (n : ℤ) * lam a = 0 := by simpa [natCast_zsmul] using congrArg lam ha
        exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
      |>.toAddMonoidHom
  invFun μ := μ.comp (zTorsionSubmodule A).mkQ.toAddMonoidHom
  map_add' _ _ := by ext x; induction x using Submodule.Quotient.induction_on with | _ _ => rfl
  map_smul' _ _ := by ext x; induction x using Submodule.Quotient.induction_on with | _ _ => rfl
  left_inv _ := by ext _; rfl
  right_inv _ := by ext x; induction x using Submodule.Quotient.induction_on with | _ _ => rfl

/-- For a finitely generated character group $A$, $\boldsymbol{\Gamma}(G)$ is free over
$\mathbb{Z}$. -/
scoped instance diagCochar_module_free (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Module.Free ℤ (DiagCochar A) := by
  have := isTorsionFree_quotient_zTorsionSubmodule A
  have : Module.Free ℤ (A ⧸ zTorsionSubmodule A) := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ (A ⧸ zTorsionSubmodule A)
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ (A ⧸ zTorsionSubmodule A))
  exact Module.Free.of_equiv
    ((diagCocharQuotEquiv A).trans ((addMonoidHomLequivInt ℤ).trans bQ.dualBasis.equivFun)).symm

/-- For a finitely generated character group $A$, $\boldsymbol{\Gamma}(G)$ is finitely generated
over $\mathbb{Z}$. -/
scoped instance diagCochar_module_finite (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Module.Finite ℤ (DiagCochar A) := by
  have := isTorsionFree_quotient_zTorsionSubmodule A
  have : Module.Free ℤ (A ⧸ zTorsionSubmodule A) := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ (A ⧸ zTorsionSubmodule A)
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ (A ⧸ zTorsionSubmodule A))
  exact Module.Finite.equiv
    ((diagCocharQuotEquiv A).trans ((addMonoidHomLequivInt ℤ).trans bQ.dualBasis.equivFun)).symm

/-- Base change of an abelian group $A$ to a characteristic-zero field $K$ kills
$\mathbb{Z}$-torsion. -/
noncomputable def baseChangeQuotEquiv (K A : Type*) [Field K] [CharZero K]
    [AddCommGroup A] :
    (K ⊗[ℤ] A) ≃ₗ[K] (K ⊗[ℤ] (A ⧸ zTorsionSubmodule A)) := by
  let invMap : (K ⊗[ℤ] (A ⧸ zTorsionSubmodule A)) →ₗ[K] (K ⊗[ℤ] A) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦ (zTorsionSubmodule A).liftQ (c • (TensorProduct.mk ℤ K A 1))
          (fun a ⟨n, hn, ha⟩ ↦ by
            have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            change c • ((1 : K) ⊗ₜ[ℤ] a) = 0
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            have h1 : c ⊗ₜ[ℤ] a = ((n : ℤ) • (c * (n : K)⁻¹)) ⊗ₜ[ℤ] a := by
              rw [zsmul_eq_mul, Int.cast_natCast, mul_comm ((n : K)), mul_assoc,
                inv_mul_cancel₀ hnK, mul_one]
            rw [h1, TensorProduct.smul_tmul, natCast_zsmul, ha, TensorProduct.tmul_zero])
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by
          induction x using Submodule.Quotient.induction_on with | _ a =>
          change (c₁ + c₂) • ((1 : K) ⊗ₜ[ℤ] a) = c₁ • ((1 : K) ⊗ₜ[ℤ] a) + c₂ • ((1 : K) ⊗ₜ[ℤ] a)
          rw [add_smul]
        map_smul' := fun k c ↦ LinearMap.ext fun x ↦ by
          induction x using Submodule.Quotient.induction_on with | _ a =>
          change (k * c) • ((1 : K) ⊗ₜ[ℤ] a) = k • (c • ((1 : K) ⊗ₜ[ℤ] a))
          rw [smul_smul] }
  refine LinearEquiv.ofLinearMap ((zTorsionSubmodule A).mkQ.baseChange K) invMap
    (TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext fun c ↦
      LinearMap.ext fun x ↦ by
        induction x using Submodule.Quotient.induction_on with | _ a =>
        change (zTorsionSubmodule A).mkQ.baseChange K (c • ((1 : K) ⊗ₜ[ℤ] a)) = c ⊗ₜ[ℤ] _
        rw [map_smul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl)
    (TensorProduct.AlgebraTensorModule.curry_injective <| LinearMap.ext fun c ↦
      LinearMap.ext fun a ↦ by
        change c • ((1 : K) ⊗ₜ[ℤ] a) = c ⊗ₜ[ℤ] a
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])

/-- Scalar-extended pairing $(K \otimes_{\mathbb{Z}} A) \to_K (K \otimes_{\mathbb{Z}}
\boldsymbol{\Gamma}(G)) \to_K K$. -/
noncomputable def scalarDiagPairing (K A : Type*) [CommRing K] [AddCommGroup A] :
    (K ⊗[ℤ] A) →ₗ[K] (K ⊗[ℤ] DiagCochar A) →ₗ[K] K :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c₁ ↦
        { toFun := fun a ↦ TensorProduct.AlgebraTensorModule.lift
            { toFun := fun c₂ ↦
                { toFun := fun lam ↦ (c₁ * c₂) * (diagPairing a lam : K)
                  map_add' := fun l₁ l₂ ↦ by simp [diagPairing, mul_add]
                  map_smul' := fun z l ↦ by simp [diagPairing]; ring }
              map_add' := fun d₁ d₂ ↦ LinearMap.ext fun lam ↦ by simp; ring
              map_smul' := fun k d ↦ LinearMap.ext fun lam ↦ by simp; ring }
          map_add' := fun a₁ a₂ ↦ TensorProduct.AlgebraTensorModule.curry_injective <|
            LinearMap.ext fun d ↦ LinearMap.ext fun lam ↦ by simp [diagPairing, mul_add]
          map_smul' := fun z a ↦ TensorProduct.AlgebraTensorModule.curry_injective <|
            LinearMap.ext fun d ↦ LinearMap.ext fun lam ↦ by simp [diagPairing]; ring }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun a ↦
        TensorProduct.AlgebraTensorModule.curry_injective <|
          LinearMap.ext fun d ↦ LinearMap.ext fun lam ↦ by simp; ring
      map_smul' := fun k c ↦ LinearMap.ext fun a ↦
        TensorProduct.AlgebraTensorModule.curry_injective <|
          LinearMap.ext fun d ↦ LinearMap.ext fun lam ↦ by simp; ring }

@[simp, grind =]
theorem scalarDiagPairing_tmul (K : Type*) [CommRing K] {A : Type*} [AddCommGroup A]
    (c₁ c₂ : K) (a : A) (lam : DiagCochar A) :
    scalarDiagPairing K A (c₁ ⊗ₜ[ℤ] a) (c₂ ⊗ₜ[ℤ] lam) = (c₁ * c₂) * (diagPairing a lam : K) :=
  rfl

/-- Perfect scalar-extended pairing equivalence $(K \otimes_{\mathbb{Z}} A) \simeq_K
\mathrm{Hom}_K(K \otimes_{\mathbb{Z}} \boldsymbol{\Gamma}(G), K)$ over a characteristic-zero
field $K$. -/
noncomputable def scalarDiagPairingEquivDualLeft (K A : Type*) [Field K] [CharZero K]
    [AddCommGroup A] [Module.Finite ℤ A] :
    (K ⊗[ℤ] A) ≃ₗ[K] Module.Dual K (K ⊗[ℤ] DiagCochar A) := by
  classical
  have := isTorsionFree_quotient_zTorsionSubmodule A
  have : Module.Free ℤ (A ⧸ zTorsionSubmodule A) := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ (A ⧸ zTorsionSubmodule A)
  let κ := Module.Free.ChooseBasisIndex ℤ (A ⧸ zTorsionSubmodule A)
  let _ := Fintype.ofFinite κ
  let bA : Module.Basis κ K (K ⊗[ℤ] A) := (bQ.baseChange K).map (baseChangeQuotEquiv K A).symm
  let eC : DiagCochar A ≃ₗ[ℤ] (κ → ℤ) :=
    (diagCocharQuotEquiv A).trans ((addMonoidHomLequivInt ℤ).trans bQ.dualBasis.equivFun)
  let bC : Module.Basis κ ℤ (DiagCochar A) := (Pi.basisFun ℤ κ).map eC.symm
  have hbC : ∀ j : κ, bC j = (diagCocharQuotEquiv A).symm (bQ.coord j).toAddMonoidHom := fun j ↦ by
    apply (diagCocharQuotEquiv A).injective
    apply (addMonoidHomLequivInt ℤ).injective
    exact bQ.ext fun i ↦ by simp [bC, eC, Pi.basisFun_apply]
  let bCK : Module.Basis κ K (K ⊗[ℤ] DiagCochar A) := bC.baseChange K
  have hpair : ∀ i j : κ, scalarDiagPairing K A (bA i) (bCK j) = if i = j then 1 else 0 := by
    intro i j
    obtain ⟨a_i, ha_i⟩ := Submodule.Quotient.mk_surjective (zTorsionSubmodule A) (bQ i)
    have hbA_i : bA i = (1 : K) ⊗ₜ[ℤ] a_i := by
      rw [Module.Basis.map_apply]
      apply (baseChangeQuotEquiv K A).injective
      rw [LinearEquiv.apply_symm_apply, Module.Basis.baseChange_apply, ← ha_i]
      rfl
    have hbCK_j : bCK j = (1 : K) ⊗ₜ[ℤ]
        ((diagCocharQuotEquiv A).symm (bQ.coord j).toAddMonoidHom) := by
      rw [Module.Basis.baseChange_apply, hbC j]
    rw [hbA_i, hbCK_j, scalarDiagPairing_tmul, mul_one, one_mul]
    have hval : diagPairing a_i ((diagCocharQuotEquiv A).symm (bQ.coord j).toAddMonoidHom) =
        if i = j then 1 else 0 := by
      change (bQ.coord j) (Submodule.Quotient.mk a_i) = _
      rw [ha_i, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hval]; split_ifs <;> simp
  exact LinearEquiv.ofLinearMap (scalarDiagPairing K A)
    (bCK.dualBasis.equiv bA (Equiv.refl κ))
    (bCK.dualBasis.ext fun j ↦ bCK.ext fun k ↦ by
      rw [LinearMap.comp_apply]
      change scalarDiagPairing K A
        (bCK.dualBasis.equiv bA (Equiv.refl κ) (bCK.dualBasis j)) (bCK k) =
        bCK.dualBasis j (bCK k)
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, hpair, Module.Basis.dualBasis_apply_self]
      simp [eq_comm])
    (bA.ext fun i ↦ by
      have heq : scalarDiagPairing K A (bA i) = bCK.dualBasis i :=
        bCK.ext fun j ↦ by rw [hpair, Module.Basis.dualBasis_apply_self]; simp [eq_comm]
      rw [LinearMap.comp_apply]
      change bCK.dualBasis.equiv bA (Equiv.refl κ) (scalarDiagPairing K A (bA i)) = bA i
      rw [heq, Module.Basis.equiv_apply, Equiv.refl_apply])

/-- Perfect scalar-extended pairing equivalence $(K \otimes_{\mathbb{Z}} \boldsymbol{\Gamma}(G))
\simeq_K \mathrm{Hom}_K(K \otimes_{\mathbb{Z}} A, K)$ over a characteristic-zero field $K$. -/
noncomputable def scalarDiagPairingEquivDualRight (K A : Type*) [Field K] [CharZero K]
    [AddCommGroup A] [Module.Finite ℤ A] :
    (K ⊗[ℤ] DiagCochar A) ≃ₗ[K] Module.Dual K (K ⊗[ℤ] A) := by
  let eL := scalarDiagPairingEquivDualLeft K A
  have : FiniteDimensional K (K ⊗[ℤ] DiagCochar A) := inferInstance
  let eEval := Module.evalEquiv K (K ⊗[ℤ] DiagCochar A)
  refine LinearEquiv.ofLinearMap (scalarDiagPairing K A).flip
    (eEval.symm.toLinearMap.comp (LinearMap.dualMap eL.symm.toLinearMap))
    (LinearMap.ext fun φ ↦ LinearMap.ext fun u ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply]
      change eEval (eEval.symm (LinearMap.dualMap eL.symm.toLinearMap φ))
        (scalarDiagPairing K A u) = φ u
      rw [LinearEquiv.apply_symm_apply, LinearMap.dualMap_apply]
      change φ (eL.symm (scalarDiagPairing K A u)) = φ u
      have hu : eL u = scalarDiagPairing K A u := rfl
      rw [← hu, eL.symm_apply_apply])
    (LinearMap.ext fun w ↦ eEval.injective <| LinearMap.ext fun ψ ↦ by
      obtain ⟨u, rfl⟩ := eL.surjective ψ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply]
      change eEval (eEval.symm (LinearMap.dualMap eL.symm.toLinearMap
        ((scalarDiagPairing K A).flip w))) (eL u) = (eL u) w
      rw [LinearEquiv.apply_symm_apply, LinearMap.dualMap_apply]
      change ((scalarDiagPairing K A).flip w) (eL.symm (eL u)) = (eL u) w
      rw [eL.symm_apply_apply]
      rfl)

/-- Perfect $\mathbb{Q}$-pairing equivalence identifying $\boldsymbol{\chi}(G)_{\mathbb{Q}}$ with
the $\mathbb{Q}$-linear dual of $\boldsymbol{\Gamma}(G)_{\mathbb{Q}}$. -/
noncomputable def ratDiagPairingEquivDualLeft (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] Module.Dual ℚ (ℚ ⊗[ℤ] DiagCochar A) :=
  scalarDiagPairingEquivDualLeft ℚ A

/-- Perfect $\mathbb{Q}$-pairing equivalence identifying $\boldsymbol{\Gamma}(G)_{\mathbb{Q}}$ with
the $\mathbb{Q}$-linear dual of $\boldsymbol{\chi}(G)_{\mathbb{Q}}$. -/
noncomputable def ratDiagPairingEquivDualRight (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    (ℚ ⊗[ℤ] DiagCochar A) ≃ₗ[ℚ] Module.Dual ℚ (ℚ ⊗[ℤ] A) :=
  scalarDiagPairingEquivDualRight ℚ A

/-- Perfect $\mathbb{R}$-pairing equivalence identifying $\boldsymbol{\chi}(G)_{\mathbb{R}}$ with
the $\mathbb{R}$-linear dual of $\boldsymbol{\Gamma}(G)_{\mathbb{R}}$. -/
noncomputable def realDiagPairingEquivDualLeft (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    (ℝ ⊗[ℤ] A) ≃ₗ[ℝ] Module.Dual ℝ (ℝ ⊗[ℤ] DiagCochar A) :=
  scalarDiagPairingEquivDualLeft ℝ A

/-- Perfect $\mathbb{R}$-pairing equivalence identifying $\boldsymbol{\Gamma}(G)_{\mathbb{R}}$ with
the $\mathbb{R}$-linear dual of $\boldsymbol{\chi}(G)_{\mathbb{R}}$. -/
noncomputable def realDiagPairingEquivDualRight (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    (ℝ ⊗[ℤ] DiagCochar A) ≃ₗ[ℝ] Module.Dual ℝ (ℝ ⊗[ℤ] A) :=
  scalarDiagPairingEquivDualRight ℝ A

/-- Every finitely generated character group $A$ admits an integral lattice embedding of
$\boldsymbol{\Gamma}(G)$ into a finite-dimensional real inner product space with integer-valued
inner product on $\boldsymbol{\Gamma}(G) \times \boldsymbol{\Gamma}(G)$. -/
theorem exists_integralLattice_inner_int (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ (r : ℕ) (iΓ : DiagCochar A →+ EuclideanSpace ℝ (Fin r)),
      TauCeti.Toric.IsIntegralLattice iΓ ∧
      ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k := by
  let r := Module.finrank ℤ (DiagCochar A)
  let b : Module.Basis (Fin r) ℤ (DiagCochar A) := Module.finBasis ℤ (DiagCochar A)
  let iΓ : DiagCochar A →+ EuclideanSpace ℝ (Fin r) :=
    { toFun := fun lam ↦ WithLp.toLp 2 fun j ↦ (b.repr lam j : ℝ)
      map_zero' := by ext j; simp
      map_add' := fun l₁ l₂ ↦ by ext j; simp }
  refine ⟨r, iΓ, TauCeti.Toric.isIntegralLattice_of_basis b
    (EuclideanSpace.basisFun (Fin r) ℝ).toBasis fun j ↦ ?_,
    fun lam₁ lam₂ ↦ ⟨∑ j : Fin r, b.repr lam₁ j * b.repr lam₂ j, ?_⟩⟩
  · ext k
    simp [iΓ, EuclideanSpace.basisFun_apply, Finsupp.single_apply, eq_comm]
  · simp [iΓ, PiLp.inner_apply, mul_comm]

end TorusAndDiagonalizableStructure

/-! #### States, State Cones, Limit Subspaces, and Cocharacter Cones -/

section LimitCones

variable {A ι V : Type*} [AddCommGroup A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The state $S_x = \{j \in \iota \mid x_j \neq 0\}$ of a point $x \in \mathbb{C}^\iota$. -/
noncomputable def pointState [Fintype ι] (x : ι → ℂ) : Finset ι :=
  let _ := Classical.decEq ℂ
  Finset.univ.filter fun j ↦ x j ≠ 0

@[simp, grind =]
theorem mem_pointState_iff [Fintype ι] {x : ι → ℂ} {j : ι} : j ∈ pointState x ↔ x j ≠ 0 := by
  classical simp [pointState]

@[simp]
theorem pointState_diagSmul [Fintype ι] (w : ι → A) (g : DiagGroupPoints A) (x : ι → ℂ) :
    pointState (diagSmul w g x) = pointState x := by
  ext j; simp [(g (Multiplicative.ofAdd (w j))).ne_zero]

/-- The polyhedral cone $\sigma_S = \{v \in V \mid \forall j \in S,\; \langle w_j, v \rangle
\ge 0\}$. -/
noncomputable def stateCone {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) (S : Finset ι) : PointedCone ℝ V where
  carrier := {v : V | ∀ j ∈ S, 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v}
  add_mem' {u v} hu hv j hj := by rw [map_add]; exact add_nonneg (hu j hj) (hv j hj)
  zero_mem' _ _ := by simp
  smul_mem' c {v} hv j hj := by
    rw [Nonneg.mk_smul, map_smul, smul_eq_mul]; exact mul_nonneg c.2 (hv j hj)

@[simp, grind =]
theorem mem_stateCone_iff {iΓ : DiagCochar A →+ V} {hΓ : TauCeti.Toric.IsIntegralLattice iΓ}
    {w : ι → A} {S : Finset ι} {v : V} :
    v ∈ stateCone hΓ w S ↔ ∀ j ∈ S, 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v := Iff.rfl

theorem stateCone_anti {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    stateCone hΓ w S₂ ≤ stateCone hΓ w S₁ :=
  fun _ hv j hj ↦ hv j (h hj)

/-- The polyhedral cone $\sigma_x = \sigma_{S_x}$ associated to $x \in \mathbb{C}^\iota$. -/
noncomputable def pointCone [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (x : ι → ℂ) : PointedCone ℝ V :=
  stateCone hΓ w (pointState x)

theorem pointCone_def [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (x : ι → ℂ) :
    pointCone hΓ w x = stateCone hΓ w (pointState x) := rfl

@[simp, grind =]
theorem mem_pointCone_iff [Fintype ι] {iΓ : DiagCochar A →+ V}
    {hΓ : TauCeti.Toric.IsIntegralLattice iΓ} {w : ι → A} {x : ι → ℂ} {v : V} :
    v ∈ pointCone hΓ w x ↔ ∀ j : ι, x j ≠ 0 → 0 ≤ hΓ.realCharacter (evalWeightHom (w j)) v := by
  simp [pointCone]

/-- Every state cone $\sigma_S$ is a rational polyhedral cone with respect to $i_\Gamma$. -/
theorem isRationalPolyhedralCone_stateCone {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (S : Finset ι) :
    IsRationalPolyhedralCone hΓ (stateCone hΓ w S) := by
  classical exact ⟨S.image fun j ↦ evalWeightHom (w j), by ext v; simp⟩

/-- Every point cone $\sigma_x$ is a rational polyhedral cone with respect to $i_\Gamma$. -/
theorem isRationalPolyhedralCone_pointCone [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (x : ι → ℂ) :
    IsRationalPolyhedralCone hΓ (pointCone hΓ w x) :=
  isRationalPolyhedralCone_stateCone hΓ w (pointState x)

/-- The linear subspace $X_\lambda = \{x \in \mathbb{C}^\iota \mid \forall j,\; x_j \neq 0 \to
\langle w_j, \lambda \rangle \ge 0\}$. -/
def limitSubspace (w : ι → A) (lam : DiagCochar A) : Set (ι → ℂ) :=
  {x : ι → ℂ | ∀ j : ι, x j ≠ 0 → 0 ≤ diagPairing (w j) lam}

theorem limitSubspace_def (w : ι → A) (lam : DiagCochar A) :
    limitSubspace w lam = {x : ι → ℂ | ∀ j : ι, x j ≠ 0 → 0 ≤ diagPairing (w j) lam} := rfl

@[simp, grind =]
theorem mem_limitSubspace_iff {w : ι → A} {lam : DiagCochar A} {x : ι → ℂ} :
    x ∈ limitSubspace w lam ↔ ∀ j : ι, x j ≠ 0 → 0 ≤ diagPairing (w j) lam := Iff.rfl

theorem mem_limitSubspace_iff_eq_zero_of_neg {w : ι → A} {lam : DiagCochar A} {x : ι → ℂ} :
    x ∈ limitSubspace w lam ↔ ∀ j : ι, diagPairing (w j) lam < 0 → x j = 0 :=
  ⟨fun hx j hlt ↦ by_contra fun hne ↦ (hx j hne).not_gt hlt,
    fun hx j hne ↦ not_lt.mp fun hlt ↦ hne (hx j hlt)⟩

/-- `limitSubspace w lam` bundled as a $\mathbb{C}$-linear subspace of $\mathbb{C}^\iota$. -/
def limitSubmodule (w : ι → A) (lam : DiagCochar A) : Submodule ℂ (ι → ℂ) where
  carrier := limitSubspace w lam
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [mem_limitSubspace_iff_eq_zero_of_neg] at hx hy ⊢
    intro j hj; simp [hx j hj, hy j hj]
  smul_mem' c {x} hx := by
    rw [mem_limitSubspace_iff_eq_zero_of_neg] at hx ⊢
    intro j hj; simp [hx j hj]

@[simp]
theorem coe_limitSubmodule (w : ι → A) (lam : DiagCochar A) :
    (limitSubmodule w lam : Set (ι → ℂ)) = limitSubspace w lam := rfl

@[simp, grind =]
theorem mem_limitSubmodule_iff {w : ι → A} {lam : DiagCochar A} {x : ι → ℂ} :
    x ∈ limitSubmodule w lam ↔ x ∈ limitSubspace w lam := Iff.rfl

/-- The set $C_x = \{\lambda \in \boldsymbol{\Gamma}(G) \mid x \in X_\lambda\}$. -/
def limitCocharSet (w : ι → A) (x : ι → ℂ) : Set (DiagCochar A) :=
  {lam : DiagCochar A | x ∈ limitSubspace w lam}

theorem limitCocharSet_def (w : ι → A) (x : ι → ℂ) :
    limitCocharSet w x = {lam : DiagCochar A | x ∈ limitSubspace w lam} := rfl

@[simp, grind =]
theorem mem_limitCocharSet_iff {w : ι → A} {x : ι → ℂ} {lam : DiagCochar A} :
    lam ∈ limitCocharSet w x ↔ ∀ j : ι, x j ≠ 0 → 0 ≤ diagPairing (w j) lam := Iff.rfl

/-- Algebraic limit characterization of $X_\lambda$: $t \mapsto \lambda(t) \cdot x$ extends to a
polynomial morphism $\mathbb{A}^1_{\mathbb{C}} \to \mathbb{A}^\iota_{\mathbb{C}}$ iff
$x \in X_\lambda$. -/
theorem exists_polynomial_eval_eq_diagSmul_iff_mem_limitSubspace (w : ι → A) (lam : DiagCochar A)
    (x : ι → ℂ) :
    (∃ P : ι → Polynomial ℂ, ∀ t : ℂˣ,
      (fun j ↦ (P j).eval (t : ℂ)) = diagSmul w (evalDiagCochar lam t) x) ↔
      x ∈ limitSubspace w lam := by
  classical
  constructor
  · rintro ⟨P, hP⟩ j hxj
    by_contra hlt
    push Not at hlt
    let k : ℕ := (-diagPairing (w j) lam).toNat
    have hk_pos : 0 < k := by have : 0 < -diagPairing (w j) lam := neg_pos.mpr hlt; omega
    have hk_eq : diagPairing (w j) lam = -(k : ℤ) := by
      have : (k : ℤ) = -diagPairing (w j) lam := Int.toNat_of_nonneg (neg_nonneg.mpr hlt.le); omega
    let Q : Polynomial ℂ := Polynomial.X ^ k * P j - Polynomial.C (x j)
    have hQ_roots : ∀ n : ℕ, Q.IsRoot ((n + 1 : ℕ) : ℂ) := fun n ↦ by
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      let u : ℂˣ := Units.mk0 ((n + 1 : ℕ) : ℂ) hn
      have eval_j := congrFun (hP u) j
      simp only [diagSmul_apply, evalDiagCochar_apply, hk_eq, zpow_neg, zpow_natCast,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at eval_j
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      change ((n + 1 : ℕ) : ℂ) ^ k * Polynomial.eval (u : ℂ) (P j) - x j = 0
      rw [eval_j, show (u : ℂ) = ((n + 1 : ℕ) : ℂ) from rfl, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero k hn), one_mul, sub_self]
    have hinf : (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)).Infinite :=
      Set.infinite_range_of_injective fun _ _ hmn ↦ Nat.succ.inj (Nat.cast_injective hmn)
    have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
      (hinf.mono fun y hy ↦ by obtain ⟨n, rfl⟩ := hy; exact hQ_roots n)
    have h0 := congrArg (Polynomial.eval 0) hQ0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, zero_pow hk_pos.ne', zero_mul, zero_sub, neg_eq_zero,
      Polynomial.eval_zero] at h0
    exact hxj h0
  · intro hx
    refine ⟨fun j ↦ if x j = 0 then 0
      else Polynomial.C (x j) * Polynomial.X ^ (diagPairing (w j) lam).toNat,
      fun t ↦ funext fun j ↦ ?_⟩
    by_cases hxj : x j = 0
    · simp [hxj]
    · have hnat : ((diagPairing (w j) lam).toNat : ℤ) = diagPairing (w j) lam :=
        Int.toNat_of_nonneg (hx j hxj)
      dsimp only
      rw [ite_eq_right (fun h ↦ absurd h hxj), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, diagSmul_apply, evalDiagCochar_apply]
      rw [← hnat, Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]

/-- Analytic punctured-neighborhood limit characterization of $X_\lambda$ on `nhdsWithin 0 {0}ᶜ`. -/
theorem exists_tendsto_nhdsWithin_iff_mem_limitSubspace (w : ι → A) (lam : DiagCochar A)
    (x : ι → ℂ) :
    (∃ y : ι → ℂ, Filter.Tendsto (fun z : ℂ ↦ fun j : ι ↦ z ^ diagPairing (w j) lam * x j)
      (nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ)) (nhds y)) ↔
      x ∈ limitSubspace w lam := by
  classical
  constructor
  · rintro ⟨y, hy⟩ j hxj
    have hyj := (tendsto_pi_nhds.mp hy) j
    by_contra hlt
    push Not at hlt
    let k : ℕ := (-diagPairing (w j) lam).toNat
    have hk_pos : 0 < k := by have : 0 < -diagPairing (w j) lam := neg_pos.mpr hlt; omega
    have hk_eq : diagPairing (w j) lam = -(k : ℤ) := by
      have : (k : ℤ) = -diagPairing (w j) lam := Int.toNat_of_nonneg (neg_nonneg.mpr hlt.le); omega
    let seq : ℕ → ℂ := fun n ↦ ((n + 1 : ℝ) : ℂ)⁻¹
    have hseq : Filter.Tendsto seq Filter.atTop (nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · have hreal : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
        have hfun : (Complex.ofReal ∘ fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) = seq := by
          ext n; simp [seq]
        rwa [hfun, Complex.ofReal_zero] at hcomp
      · simp only [seq, mem_compl_iff, mem_singleton_iff, inv_eq_zero, Complex.ofReal_eq_zero]
        positivity
    have hcomp := (continuous_norm.tendsto (y j)).comp (hyj.comp hseq)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcomp 1 one_pos
    let M : ℕ := max N (Nat.ceil ((‖y j‖ + 2) / ‖x j‖))
    have hdist := hN M (le_max_left _ _)
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply] at hdist
    have hnormM : ‖seq M ^ diagPairing (w j) lam * x j‖ = (M + 1 : ℝ) ^ k * ‖x j‖ := by
      have hM : (0 : ℝ) < M + 1 := by positivity
      rw [hk_eq, norm_mul, norm_zpow, zpow_neg, zpow_natCast, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hM, inv_pow, inv_inv]
    have hub : (M + 1 : ℝ) ^ k * ‖x j‖ < ‖y j‖ + 1 := by
      rw [← hnormM]; linarith [(abs_lt.mp hdist).2]
    have h1 : (M + 1 : ℝ) ≤ (M + 1 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M + 1) hk_pos
    have hxj_pos : 0 < ‖x j‖ := norm_pos_iff.mpr hxj
    have hceil : (‖y j‖ + 2) / ‖x j‖ ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
    have h2 : ‖y j‖ + 2 ≤ (M : ℝ) * ‖x j‖ := (div_le_iff₀ hxj_pos).mp hceil
    have h3 : (M + 1 : ℝ) * ‖x j‖ ≤ (M + 1 : ℝ) ^ k * ‖x j‖ :=
      mul_le_mul_of_nonneg_right h1 hxj_pos.le
    linarith
  · intro hx
    refine ⟨fun j ↦ if diagPairing (w j) lam = 0 then x j else 0, tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    by_cases hxj : x j = 0
    · simp only [hxj, mul_zero, ite_self]; exact tendsto_const_nhds
    · rcases (hx j hxj).eq_or_lt with h0 | hpos
      · have h0' : diagPairing (w j) lam = 0 := h0.symm
        simp only [h0', ↓reduceIte, zpow_zero, one_mul]
        exact tendsto_const_nhds
      · simp only [hpos.ne', ↓reduceIte]
        let k : ℕ := (diagPairing (w j) lam).toNat
        have hk_pos : 0 < k := by omega
        have hk_eq : diagPairing (w j) lam = (k : ℤ) := (Int.toNat_of_nonneg (hx j hxj)).symm
        rw [hk_eq]
        simp only [zpow_natCast]
        have hcont : Continuous fun z : ℂ ↦ z ^ k * x j := (continuous_pow k).mul continuous_const
        simpa [zero_pow hk_pos.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Analytic limit characterization of $X_\lambda$ via `evalDiagCochar` on `{z : ℂ // z ≠ 0}`. -/
theorem exists_tendsto_evalDiagCochar_iff_mem_limitSubspace (w : ι → A) (lam : DiagCochar A)
    (x : ι → ℂ) :
    (∃ y : ι → ℂ, Filter.Tendsto
      (fun t : {z : ℂ // z ≠ 0} ↦ diagSmul w (evalDiagCochar lam (Units.mk0 t.1 t.2)) x)
      (Filter.comap (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) (nhds 0)) (nhds y)) ↔
      x ∈ limitSubspace w lam := by
  rw [← exists_tendsto_nhdsWithin_iff_mem_limitSubspace w lam x]
  have hfun : (fun t : {z : ℂ // z ≠ 0} ↦ diagSmul w (evalDiagCochar lam (Units.mk0 t.1 t.2)) x) =
      (fun z : ℂ ↦ fun j : ι ↦ z ^ diagPairing (w j) lam * x j) ∘ Subtype.val := by
    ext t j; simp [diagSmul_apply, evalDiagCochar_apply]
  rw [hfun]
  refine exists_congr fun y ↦ ?_
  have hmap : Filter.map (Subtype.val : {z : ℂ // z ≠ 0} → ℂ)
      (Filter.comap Subtype.val (nhds 0)) = nhdsWithin (0 : ℂ) ({0}ᶜ : Set ℂ) := by
    rw [nhdsWithin, Filter.map_comap]
    congr 2; ext z; simp
  rw [← Filter.tendsto_map'_iff, hmap]

/-- The lattice points of $\sigma_x$ under $i_\Gamma$ are precisely $C_x$. -/
theorem preimage_pointCone_eq_limitCocharSet [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (x : ι → ℂ) :
    {lam : DiagCochar A | iΓ lam ∈ pointCone hΓ w x} = limitCocharSet w x := by
  ext lam
  simp only [mem_ofPred_eq, mem_pointCone_iff, TauCeti.Toric.IsIntegralLattice.realCharacter_apply,
    evalWeightHom_apply, mem_limitCocharSet_iff]
  exact forall₂_congr fun _ _ ↦ Int.cast_nonneg_iff

theorem mem_pointCone_iΓ_iff [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) {w : ι → A} {x : ι → ℂ} {lam : DiagCochar A} :
    iΓ lam ∈ pointCone hΓ w x ↔ lam ∈ limitCocharSet w x :=
  Set.ext_iff.mp (preimage_pointCone_eq_limitCocharSet hΓ w x) lam

/-- For any rational polyhedral cone $\sigma$ with respect to $i : M \to_+ V$, the real pointed
cone spanned by its lattice points equals $\sigma$. -/
theorem hull_image_latticePoints_eq_of_isRationalPolyhedralCone {M : Type*} [AddCommGroup M]
    {i : M →+ V} (hM : TauCeti.Toric.IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRationalPolyhedralCone hM σ) :
    PointedCone.hull ℝ (i '' {m : M | i m ∈ σ}) = σ := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hm, h⟩ ↦ h ▸ hm) ?_
  obtain ⟨S, hS⟩ := hσ
  have := hM.free; have := hM.finite
  let bM := Module.finBasis ℤ M
  let bMR := hM.isBaseChange.basis bM
  let initM : Finset M := (Finset.univ.image bM) ∪ (Finset.univ.image fun j ↦ -bM j)
  have hinit_top : PointedCone.hull ℝ (initM.image i : Set V) = ⊤ := by
    refine top_unique fun v _ ↦ ?_
    rw [← bMR.sum_repr v]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hbMR : bMR j = i (bM j) := by simpa using hM.isBaseChange.basis_apply bM j
    rw [hbMR]
    rcases le_or_gt 0 (bMR.repr v j) with hnn | hneg
    · exact PointedCone.smul_mem _ hnn (PointedCone.subset_hull (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem i (Finset.mem_union_left _
          (Finset.mem_image_of_mem bM (Finset.mem_univ j))))))
    · have hrew : bMR.repr v j • i (bM j) = (-bMR.repr v j) • i (-bM j) := by
        rw [map_neg, smul_neg, neg_smul, neg_neg]
      rw [hrew]
      exact PointedCone.smul_mem _ (neg_nonneg.mpr hneg.le) (PointedCone.subset_hull
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem i (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))
  have hcut : ∀ T : Finset (M →+ ℤ), ∃ G : Finset M,
      PointedCone.hull ℝ (G.image i : Set V) =
        PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)
          (T.image hM.realCharacter : Set (Module.Dual ℝ V)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨initM, by simpa using hinit_top⟩
    | insert φ T _ ih =>
      obtain ⟨G, hG⟩ := ih
      let H : Finset V := (G.image i).halfspaceGenerators (hM.realCharacter φ)
      have hH_range : ∀ u ∈ H, ∃ m : M, i m = u := by
        intro u hu
        rcases Finset.mem_halfspaceGenerators_iff.mp hu with ⟨huG, -⟩ |
            ⟨u₁, hu₁, u₂, hu₂, -, -, rfl⟩
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp huG; exact ⟨m, rfl⟩
        · obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp hu₁
          obtain ⟨m₂, -, rfl⟩ := Finset.mem_image.mp hu₂
          exact ⟨(-φ m₂) • m₁ + φ m₁ • m₂, by
            simp [LinearMap.boundaryCombination_def, map_add, map_zsmul,
              ← Int.cast_smul_eq_zsmul ℝ]⟩
      choose mOf hmOf using fun u : H ↦ hH_range u.1 u.2
      let G' : Finset M := Finset.univ.image mOf
      have hG'_img : G'.image i = H := by
        ext u
        refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨x, -, hx_eq⟩ := Finset.mem_image.mp hm
          rw [← hx_eq, hmOf x]
          exact x.2
        · rw [Finset.mem_image]
          exact ⟨mOf ⟨u, hu⟩, Finset.mem_image_of_mem mOf (Finset.mem_univ (⟨u, hu⟩ : H)),
            hmOf ⟨u, hu⟩⟩
      exact ⟨G', by rw [hG'_img, Finset.hull_halfspaceGenerators, hG, Finset.image_insert,
        Finset.coe_insert, PointedCone.dual_insert, inf_comm]⟩
  obtain ⟨G, hG⟩ := hcut S
  have hσ_eq : σ = PointedCone.hull ℝ (G.image i : Set V) := by
    ext v
    have hv := SetLike.ext_iff.mp hG v
    rw [← SetLike.mem_coe, hS]
    simpa [PointedCone.mem_dual] using hv.symm
  rw [hσ_eq]
  refine Submodule.span_mono fun w hw ↦ ?_
  rw [Finset.mem_coe] at hw
  obtain ⟨m, hmG, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨m, ?_, rfl⟩
  have hm_mem : i m ∈ PointedCone.hull ℝ (G.image i : Set V) :=
    PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem i hmG))
  exact hσ_eq.symm ▸ hm_mem

/-- The real pointed cone spanned by $i_\Gamma(C_x)$ equals $\sigma_x$ (`pointCone hΓ w x`). -/
theorem hull_image_limitCocharSet_eq_pointCone [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (x : ι → ℂ) :
    PointedCone.hull ℝ (iΓ '' limitCocharSet w x) = pointCone hΓ w x := by
  rw [← preimage_pointCone_eq_limitCocharSet hΓ w x]
  exact hull_image_latticePoints_eq_of_isRationalPolyhedralCone hΓ
    (isRationalPolyhedralCone_pointCone hΓ w x)

end LimitCones

end Papers.arxiv_2102_02686

