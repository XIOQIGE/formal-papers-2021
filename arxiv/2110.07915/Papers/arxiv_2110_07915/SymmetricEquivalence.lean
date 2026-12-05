module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07915.KrullSchmidtDecomposition

/-!
# Symmetric Equivalence, Center Isomorphism, and Radical-Indecomposable Reduction

Given `d`-linear maps `Δ : (Fin d → U) →ₘₗ[k] S` and `Θ : (Fin d → V) →ₘₗ[k] T` (specializing to
`d`-linear forms when `S = T = k`), this module develops symmetric equivalence, isomorphism, and
congruence of `d`-linear maps, slot-ratio units in the center, invariance of the center `k`-algebra
under symmetric equivalence, preservation of the joint radical, and the Krull–Schmidt reduction of
symmetric equivalence to radical zero summands and jointly nondegenerate indecomposable summands.

## Main declarations

* `IsSymmetricallyEquivalentWith`, `IsIsomorphicWith`, `IsSymmetricallyEquivalent`,
  `IsIsomorphic`, `IsFormSymmetricallyEquivalent`, `IsCongruent`: fixed-target-isomorphism,
  variable-target-isomorphism (`≃_s` and `≅`), and fixed-target (congruence) relations on
  `d`-linear maps and forms, with equivalence-relation, unit-scaling, and outer/`Π`-direct-sum
  compatibility APIs.
* `trans_symm_mem_centerSubmodule`, `symm_trans_mem_centerSubmodule`, `slotRatioCenterUnit`:
  slot-ratio linear equivalences `φ_k⁻¹ ∘ φ_l ∈ Z(U, S, Δ)` and `φ_k ∘ φ_l⁻¹ ∈ Z(V, T, Θ)` without
  nondegeneracy, bundled for `3 ≤ d` as center units `slotRatioCenterUnit` satisfying
  `φ_i = slotRatioCenterUnit i j ∘ₗ φ_j`.
* `conj_eq_of_mem_center_of_symmetricallyEquivalent`, `conj_mem_center_of_symmetricallyEquivalent`,
  `centerEquivOfSymmetricallyEquivalent`, `nonempty_center_algEquiv_of_isSymmetricallyEquivalent`,
  `form_nonempty_center_algEquiv_of_isFormSymmetricallyEquivalent`: slot-independent conjugation
  `k`-algebra isomorphism `center Δ hd ≃ₐ[k] center Θ hd` between jointly nondegenerate
  symmetrically equivalent `d`-linear maps (`3 ≤ d`).
* `map_jointRadical_of_symmetricallyEquivalent`, `jointRadicalEquivOfSymmetricallyEquivalent`,
  `quotientJointRadicalEquivOfSymmetricallyEquivalent`,
  `IsSymmetricallyEquivalentWith.quotientJointRadical`: preservation of `jointRadical` and
  symmetric equivalence on `quotientJointRadical`.
* `exists_equiv_isSymmetricallyEquivalentWith_of_isIndecomposable`,
  `exists_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable`,
  `exists_fin_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable`,
  `exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith`: Krull–Schmidt
  uniqueness and canonical outer-direct-sum decomposition into radical zero summands and nonzero
  (jointly nondegenerate) indecomposable summands under symmetric equivalence.
* `not_card_eq_of_zero_indecomposable_summands`: explicit `ℂ³` counterexample when `1`-dimensional
  zero indecomposable summands are not excluded.

## Source correspondence

Corresponds to `main.tex`:
* `\label{mm2}` (1)–(2) (ll. 211–216): `IsSymmetricallyEquivalentWith`, `IsIsomorphicWith`,
  `IsSymmetricallyEquivalent`, `IsIsomorphic`, `IsFormSymmetricallyEquivalent`, `IsCongruent`.
* `\label{sc}` (ll. 251–288): `trans_symm_mem_centerSubmodule`, `symm_trans_mem_centerSubmodule`,
  `slotRatioCenterUnit`, `centerEquivOfSymmetricallyEquivalent`,
  `nonempty_center_algEquiv_of_isSymmetricallyEquivalent`,
  `form_nonempty_center_algEquiv_of_isFormSymmetricallyEquivalent`.
* `\label{sm}` (1) (ll. 319, 326–336): `map_jointRadical_of_symmetricallyEquivalent`,
  `IsSymmetricallyEquivalentWith.quotientJointRadical`,
  `exists_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable`,
  `exists_fin_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable`,
  `exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith`.

## Formalization notes

* `\label{sm}` (1) (`main.tex` line 319): A zero `d`-linear map on a `1`-dimensional vector space is
  indecomposable because a `1`-dimensional space has no nontrivial direct-sum splitting. Without
  requiring the indecomposable summands `Δ_1, …, Δ_r` and `Θ_1, …, Θ_s` to be nonzero (equivalently,
  absorbing the entire joint radical into `Δ_0` and `Θ_0`), `r = s` fails: on `ℂ³` with `d = 3`,
  `0 = 0_{ℂ²} ⊕ 0_{ℂ}` (`r = 1`) and `0 = 0_{ℂ} ⊕ 0_{ℂ} ⊕ 0_{ℂ}` (`s = 2`), refuted in
  `not_card_eq_of_zero_indecomposable_summands`. Requiring `Δ_i ≠ 0` and `Θ_j ≠ 0` for `i, j ≥ 1`
  forces `U_0 = jointRadical Δ`, `V_0 = jointRadical Θ`, and joint nondegeneracy of all remaining
  summands, recovering `r = s` and summandwise symmetric equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

private theorem exists_perm_apply_eq_of_ne {α : Type*} {i j k_idx l_idx : α}
    (hij : i ≠ j) (hkl : k_idx ≠ l_idx) :
    ∃ σ : Equiv.Perm α, σ i = k_idx ∧ σ j = l_idx := by
  classical
  let σ₁ : Equiv.Perm α := Equiv.swap i k_idx
  have hj1 : σ₁ j ≠ k_idx := fun h ↦
    hij (σ₁.injective ((Equiv.swap_apply_left i k_idx).trans h.symm))
  refine ⟨σ₁.trans (Equiv.swap (σ₁ j) l_idx), ?_, by simp⟩
  simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hj1.symm hkl

/-! ### 1. Symmetric equivalence, isomorphism, and congruence -/

section Definitions

variable {k U V W S T R' : Type*} {d : ℕ} [CommSemiring k]
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  [AddCommMonoid S] [Module k S] [AddCommMonoid T] [Module k T] [AddCommMonoid R'] [Module k R']

/-- Symmetric equivalence with respect to a fixed target `k`-linear equivalence `ψ : S ≃ₗ[k] T`:
existence of `φ : Fin d → (U ≃ₗ[k] V)` with `ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i))` for all `σ, u`. -/
def IsSymmetricallyEquivalentWith (ψ : S ≃ₗ[k] T)
    (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ φ : Fin d → (U ≃ₗ[k] V),
    ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i))

theorem isSymmetricallyEquivalentWith_def (ψ : S ≃ₗ[k] T)
    (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsSymmetricallyEquivalentWith ψ Δ Θ ↔ ∃ φ : Fin d → (U ≃ₗ[k] V),
      ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)) := Iff.rfl

@[simp, grind =] theorem isSymmetricallyEquivalentWith_iff {ψ : S ≃ₗ[k] T}
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsSymmetricallyEquivalentWith ψ Δ Θ ↔ ∃ φ : Fin d → (U ≃ₗ[k] V),
      ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)) := Iff.rfl

/-- Isomorphism with respect to a fixed target `k`-linear equivalence `ψ : S ≃ₗ[k] T`: existence of
`φ : U ≃ₗ[k] V` with `ψ (Δ u) = Θ (fun i ↦ φ (u i))` for all `u`. -/
def IsIsomorphicWith (ψ : S ≃ₗ[k] T) (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ φ : U ≃ₗ[k] V, ∀ u : Fin d → U, ψ (Δ u) = Θ (fun i ↦ φ (u i))

theorem isIsomorphicWith_def (ψ : S ≃ₗ[k] T)
    (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsIsomorphicWith ψ Δ Θ ↔ ∃ φ : U ≃ₗ[k] V, ∀ u : Fin d → U, ψ (Δ u) = Θ (fun i ↦ φ (u i)) :=
  Iff.rfl

@[simp, grind =] theorem isIsomorphicWith_iff {ψ : S ≃ₗ[k] T}
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsIsomorphicWith ψ Δ Θ ↔ ∃ φ : U ≃ₗ[k] V, ∀ u : Fin d → U, ψ (Δ u) = Θ (fun i ↦ φ (u i)) :=
  Iff.rfl

/-- Symmetric equivalence of `d`-linear maps: existence of `φ : Fin d → (U ≃ₗ[k] V)` and
`ψ : S ≃ₗ[k] T` with `ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i))` for all `σ, u`. -/
def IsSymmetricallyEquivalent (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ (φ : Fin d → (U ≃ₗ[k] V)) (ψ : S ≃ₗ[k] T),
    ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i))

theorem isSymmetricallyEquivalent_def (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsSymmetricallyEquivalent Δ Θ ↔ ∃ (φ : Fin d → (U ≃ₗ[k] V)) (ψ : S ≃ₗ[k] T),
      ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)) := Iff.rfl

@[simp, grind =] theorem isSymmetricallyEquivalent_iff
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsSymmetricallyEquivalent Δ Θ ↔ ∃ (φ : Fin d → (U ≃ₗ[k] V)) (ψ : S ≃ₗ[k] T),
      ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)) := Iff.rfl

/-- Isomorphism of `d`-linear maps: existence of `φ : U ≃ₗ[k] V` and `ψ : S ≃ₗ[k] T` satisfying
`ψ (Δ u) = Θ (fun i ↦ φ (u i))` for all `u`. -/
def IsIsomorphic (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ (φ : U ≃ₗ[k] V) (ψ : S ≃ₗ[k] T), ∀ u : Fin d → U, ψ (Δ u) = Θ (fun i ↦ φ (u i))

theorem isIsomorphic_def (Δ : (Fin d → U) →ₘₗ[k] S) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsIsomorphic Δ Θ ↔
      ∃ (φ : U ≃ₗ[k] V) (ψ : S ≃ₗ[k] T), ∀ u : Fin d → U, ψ (Δ u) = Θ (fun i ↦ φ (u i)) := Iff.rfl

@[simp, grind =] theorem isIsomorphic_iff {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsIsomorphic Δ Θ ↔
      ∃ (φ : U ≃ₗ[k] V) (ψ : S ≃ₗ[k] T), ∀ u : Fin d → U, ψ (Δ u) = Θ (fun i ↦ φ (u i)) := Iff.rfl

/-- Fixed-target symmetric equivalence of `d`-linear maps (forms when `T = k`): existence of
`φ : Fin d → (U ≃ₗ[k] V)` with `Δ u = Θ (fun i ↦ φ (σ i) (u i))` for all `σ, u`. -/
def IsFormSymmetricallyEquivalent (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ φ : Fin d → (U ≃ₗ[k] V),
    ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), Δ u = Θ (fun i ↦ φ (σ i) (u i))

theorem isFormSymmetricallyEquivalent_def (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsFormSymmetricallyEquivalent Δ Θ ↔ ∃ φ : Fin d → (U ≃ₗ[k] V),
      ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), Δ u = Θ (fun i ↦ φ (σ i) (u i)) := Iff.rfl

@[simp, grind =] theorem isFormSymmetricallyEquivalent_iff
    {Δ : (Fin d → U) →ₘₗ[k] T} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsFormSymmetricallyEquivalent Δ Θ ↔ ∃ φ : Fin d → (U ≃ₗ[k] V),
      ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), Δ u = Θ (fun i ↦ φ (σ i) (u i)) := Iff.rfl

/-- Congruence of `d`-linear maps with common target `T` (forms when `T = k`): existence of
`φ : U ≃ₗ[k] V` with `Δ u = Θ (fun i ↦ φ (u i))` for all `u`. -/
def IsCongruent (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → V) →ₘₗ[k] T) : Prop :=
  ∃ φ : U ≃ₗ[k] V, ∀ u : Fin d → U, Δ u = Θ (fun i ↦ φ (u i))

theorem isCongruent_def (Δ : (Fin d → U) →ₘₗ[k] T) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsCongruent Δ Θ ↔ ∃ φ : U ≃ₗ[k] V, ∀ u : Fin d → U, Δ u = Θ (fun i ↦ φ (u i)) := Iff.rfl

@[simp, grind =] theorem isCongruent_iff {Δ : (Fin d → U) →ₘₗ[k] T} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsCongruent Δ Θ ↔ ∃ φ : U ≃ₗ[k] V, ∀ u : Fin d → U, Δ u = Θ (fun i ↦ φ (u i)) := Iff.rfl

section MapProps

variable {ψ ψ₁ : S ≃ₗ[k] T} {ψ₂ : T ≃ₗ[k] R'}
  {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} {Ξ : (Fin d → W) →ₘₗ[k] R'}

theorem isSymmetricallyEquivalent_iff_exists_with :
    IsSymmetricallyEquivalent Δ Θ ↔ ∃ ψ : S ≃ₗ[k] T, IsSymmetricallyEquivalentWith ψ Δ Θ :=
  exists_comm

theorem isIsomorphic_iff_exists_with :
    IsIsomorphic Δ Θ ↔ ∃ ψ : S ≃ₗ[k] T, IsIsomorphicWith ψ Δ Θ := exists_comm

theorem IsSymmetricallyEquivalentWith.isSymmetricallyEquivalent
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ) : IsSymmetricallyEquivalent Δ Θ :=
  isSymmetricallyEquivalent_iff_exists_with.mpr ⟨ψ, h⟩

theorem IsIsomorphicWith.isIsomorphic (h : IsIsomorphicWith ψ Δ Θ) : IsIsomorphic Δ Θ :=
  isIsomorphic_iff_exists_with.mpr ⟨ψ, h⟩

theorem IsSymmetricallyEquivalentWith.refl (Δ : (Fin d → U) →ₘₗ[k] S) :
    IsSymmetricallyEquivalentWith (LinearEquiv.refl k S) Δ Δ :=
  ⟨fun _ ↦ LinearEquiv.refl k U, fun _ _ ↦ rfl⟩
theorem IsSymmetricallyEquivalentWith.symm (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    IsSymmetricallyEquivalentWith ψ.symm Θ Δ :=
  let ⟨φ, hφ⟩ := h
  ⟨fun i ↦ (φ i).symm, fun σ v ↦ ψ.injective (by rw [ψ.apply_symm_apply, hφ σ]; simp)⟩
theorem IsSymmetricallyEquivalentWith.trans (h₁ : IsSymmetricallyEquivalentWith ψ₁ Δ Θ)
    (h₂ : IsSymmetricallyEquivalentWith ψ₂ Θ Ξ) :
    IsSymmetricallyEquivalentWith (ψ₁.trans ψ₂) Δ Ξ := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂
  exact ⟨fun i ↦ (φ₁ i).trans (φ₂ i), fun σ u ↦ by
    rw [LinearEquiv.trans_apply, hφ₁ σ u, hφ₂ σ]; rfl⟩

theorem IsIsomorphicWith.refl (Δ : (Fin d → U) →ₘₗ[k] S) :
    IsIsomorphicWith (LinearEquiv.refl k S) Δ Δ := ⟨LinearEquiv.refl k U, fun _ ↦ rfl⟩
theorem IsIsomorphicWith.symm (h : IsIsomorphicWith ψ Δ Θ) : IsIsomorphicWith ψ.symm Θ Δ :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, fun v ↦ ψ.injective (by rw [ψ.apply_symm_apply, hφ]; simp)⟩
theorem IsIsomorphicWith.trans (h₁ : IsIsomorphicWith ψ₁ Δ Θ) (h₂ : IsIsomorphicWith ψ₂ Θ Ξ) :
    IsIsomorphicWith (ψ₁.trans ψ₂) Δ Ξ := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂
  exact ⟨φ₁.trans φ₂, fun u ↦ by rw [LinearEquiv.trans_apply, hφ₁ u, hφ₂]; rfl⟩

theorem IsSymmetricallyEquivalent.refl (Δ : (Fin d → U) →ₘₗ[k] S) :
    IsSymmetricallyEquivalent Δ Δ :=
  (IsSymmetricallyEquivalentWith.refl Δ).isSymmetricallyEquivalent
theorem IsSymmetricallyEquivalent.symm (h : IsSymmetricallyEquivalent Δ Θ) :
    IsSymmetricallyEquivalent Θ Δ :=
  let ⟨_, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h; hψ.symm.isSymmetricallyEquivalent
theorem IsSymmetricallyEquivalent.trans (h₁ : IsSymmetricallyEquivalent Δ Θ)
    (h₂ : IsSymmetricallyEquivalent Θ Ξ) : IsSymmetricallyEquivalent Δ Ξ :=
  let ⟨_, hψ₁⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h₁
  let ⟨_, hψ₂⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h₂
  (hψ₁.trans hψ₂).isSymmetricallyEquivalent

theorem IsIsomorphic.refl (Δ : (Fin d → U) →ₘₗ[k] S) : IsIsomorphic Δ Δ :=
  (IsIsomorphicWith.refl Δ).isIsomorphic
theorem IsIsomorphic.symm (h : IsIsomorphic Δ Θ) : IsIsomorphic Θ Δ :=
  let ⟨_, hψ⟩ := isIsomorphic_iff_exists_with.mp h; hψ.symm.isIsomorphic
theorem IsIsomorphic.trans (h₁ : IsIsomorphic Δ Θ) (h₂ : IsIsomorphic Θ Ξ) : IsIsomorphic Δ Ξ :=
  let ⟨_, hψ₁⟩ := isIsomorphic_iff_exists_with.mp h₁
  let ⟨_, hψ₂⟩ := isIsomorphic_iff_exists_with.mp h₂
  (hψ₁.trans hψ₂).isIsomorphic

theorem IsIsomorphicWith.isSymmetricallyEquivalentWith (h : IsIsomorphicWith ψ Δ Θ) :
    IsSymmetricallyEquivalentWith ψ Δ Θ := let ⟨φ, hφ⟩ := h; ⟨fun _ ↦ φ, fun _ u ↦ hφ u⟩
theorem IsIsomorphic.isSymmetricallyEquivalent (h : IsIsomorphic Δ Θ) :
    IsSymmetricallyEquivalent Δ Θ :=
  let ⟨_, hψ⟩ := isIsomorphic_iff_exists_with.mp h
  hψ.isSymmetricallyEquivalentWith.isSymmetricallyEquivalent

private def unitsSmulLinearEquiv (a : kˣ) (φ : U ≃ₗ[k] V) : U ≃ₗ[k] V :=
  { toLinearMap := (a : k) • φ.toLinearMap, invFun := fun v ↦ (↑a⁻¹ : k) • φ.symm v
    left_inv := fun _ ↦ by simp [smul_smul], right_inv := fun _ ↦ by simp [smul_smul] }

/-- If `1 ≤ d` and `Δ` is isomorphic with respect to `ψ` to `(a : k) • Θ` (`a : kˣ`), then `Δ` is
symmetrically equivalent to `Θ` with respect to `ψ` by absorbing `a` into slot `0`. -/
theorem isSymmetricallyEquivalentWith_of_isIsomorphicWith_units_smul (hd : 1 ≤ d) (a : kˣ)
    (h : IsIsomorphicWith ψ Δ ((a : k) • Θ)) : IsSymmetricallyEquivalentWith ψ Δ Θ := by
  obtain ⟨φ, hφ⟩ := h
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun j ↦ if j = j₀ then unitsSmulLinearEquiv a φ else φ, fun σ u ↦ ?_⟩
  let i₀ : Fin d := σ.symm j₀
  have hfun : (fun i ↦ (if σ i = j₀ then unitsSmulLinearEquiv a φ else φ) (u i)) =
      Function.update (fun i ↦ φ (u i)) i₀ ((a : k) • φ (u i₀)) := by
    ext i; rcases eq_or_ne i i₀ with rfl | hii₀
    · simp [i₀, unitsSmulLinearEquiv]
    · simp [show σ i ≠ j₀ from fun hs ↦ hii₀ (by simpa [i₀] using congrArg σ.symm hs), hii₀]
  rw [hfun, Θ.map_update_smul, RingHom.id_apply, Function.update_eq_self, hφ u, smul_apply]

theorem isSymmetricallyEquivalent_of_isIsomorphic_units_smul (hd : 1 ≤ d) (a : kˣ)
    (h : IsIsomorphic Δ ((a : k) • Θ)) : IsSymmetricallyEquivalent Δ Θ :=
  let ⟨_, hψ⟩ := isIsomorphic_iff_exists_with.mp h
  (isSymmetricallyEquivalentWith_of_isIsomorphicWith_units_smul hd a hψ).isSymmetricallyEquivalent
end MapProps

section FormProps
variable {Δ : (Fin d → U) →ₘₗ[k] T} {Θ : (Fin d → V) →ₘₗ[k] T} {Ξ : (Fin d → W) →ₘₗ[k] T}

theorem isFormSymmetricallyEquivalent_iff_with_refl :
    IsFormSymmetricallyEquivalent Δ Θ ↔ IsSymmetricallyEquivalentWith (LinearEquiv.refl k T) Δ Θ :=
  Iff.rfl
theorem isCongruent_iff_with_refl :
    IsCongruent Δ Θ ↔ IsIsomorphicWith (LinearEquiv.refl k T) Δ Θ := Iff.rfl
theorem IsFormSymmetricallyEquivalent.isSymmetricallyEquivalent
    (h : IsFormSymmetricallyEquivalent Δ Θ) : IsSymmetricallyEquivalent Δ Θ :=
  (isFormSymmetricallyEquivalent_iff_with_refl.mp h).isSymmetricallyEquivalent
theorem IsCongruent.isIsomorphic (h : IsCongruent Δ Θ) : IsIsomorphic Δ Θ :=
  (isCongruent_iff_with_refl.mp h).isIsomorphic

theorem IsFormSymmetricallyEquivalent.refl (Δ : (Fin d → U) →ₘₗ[k] T) :
    IsFormSymmetricallyEquivalent Δ Δ :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr (IsSymmetricallyEquivalentWith.refl Δ)
theorem IsFormSymmetricallyEquivalent.symm (h : IsFormSymmetricallyEquivalent Δ Θ) :
    IsFormSymmetricallyEquivalent Θ Δ :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr
    (IsSymmetricallyEquivalentWith.symm (isFormSymmetricallyEquivalent_iff_with_refl.mp h))
theorem IsFormSymmetricallyEquivalent.trans (h₁ : IsFormSymmetricallyEquivalent Δ Θ)
    (h₂ : IsFormSymmetricallyEquivalent Θ Ξ) : IsFormSymmetricallyEquivalent Δ Ξ :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr (IsSymmetricallyEquivalentWith.trans
    (isFormSymmetricallyEquivalent_iff_with_refl.mp h₁)
    (isFormSymmetricallyEquivalent_iff_with_refl.mp h₂))

theorem IsCongruent.refl (Δ : (Fin d → U) →ₘₗ[k] T) : IsCongruent Δ Δ :=
  isCongruent_iff_with_refl.mpr (IsIsomorphicWith.refl Δ)
theorem IsCongruent.symm (h : IsCongruent Δ Θ) : IsCongruent Θ Δ :=
  isCongruent_iff_with_refl.mpr (IsIsomorphicWith.symm (isCongruent_iff_with_refl.mp h))
theorem IsCongruent.trans (h₁ : IsCongruent Δ Θ) (h₂ : IsCongruent Θ Ξ) : IsCongruent Δ Ξ :=
  isCongruent_iff_with_refl.mpr
    (IsIsomorphicWith.trans (isCongruent_iff_with_refl.mp h₁) (isCongruent_iff_with_refl.mp h₂))

theorem IsCongruent.isFormSymmetricallyEquivalent (h : IsCongruent Δ Θ) :
    IsFormSymmetricallyEquivalent Δ Θ :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr
    (IsIsomorphicWith.isSymmetricallyEquivalentWith (isCongruent_iff_with_refl.mp h))
theorem isFormSymmetricallyEquivalent_of_isCongruent_units_smul (hd : 1 ≤ d) (a : kˣ)
    (h : IsCongruent Δ ((a : k) • Θ)) : IsFormSymmetricallyEquivalent Δ Θ :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr
    (isSymmetricallyEquivalentWith_of_isIsomorphicWith_units_smul hd a
      (isCongruent_iff_with_refl.mp h))
end FormProps

/-- Pulling back all slots of `Θ` along a `k`-linear equivalence `e : U ≃ₗ[k] V` yields a congruent
`d`-linear map. -/
theorem isCongruent_compLinearMap_equiv (e : U ≃ₗ[k] V) (Θ : (Fin d → V) →ₘₗ[k] T) :
    IsCongruent (Θ.compLinearMap fun _ ↦ e.toLinearMap) Θ := ⟨e, fun _ ↦ rfl⟩

section DirectSumCompat

variable {U₁ U₂ V₁ V₂ : Type*}
  [AddCommMonoid U₁] [Module k U₁] [AddCommMonoid U₂] [Module k U₂]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

theorem IsSymmetricallyEquivalentWith.outerDirectSum {ψ : S ≃ₗ[k] T}
    {Δ₁ : (Fin d → U₁) →ₘₗ[k] S} {Δ₂ : (Fin d → U₂) →ₘₗ[k] S}
    {Θ₁ : (Fin d → V₁) →ₘₗ[k] T} {Θ₂ : (Fin d → V₂) →ₘₗ[k] T}
    (h₁ : IsSymmetricallyEquivalentWith ψ Δ₁ Θ₁) (h₂ : IsSymmetricallyEquivalentWith ψ Δ₂ Θ₂) :
    IsSymmetricallyEquivalentWith ψ (outerDirectSum Δ₁ Δ₂) (outerDirectSum Θ₁ Θ₂) := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨fun i ↦ (φ₁ i).prodCongr (φ₂ i), fun σ u ↦ ?_⟩
  rw [outerDirectSum_apply, _root_.map_add, hφ₁ σ (Prod.fst ∘ u), hφ₂ σ (Prod.snd ∘ u),
    outerDirectSum_apply]; rfl
theorem IsIsomorphicWith.outerDirectSum {ψ : S ≃ₗ[k] T}
    {Δ₁ : (Fin d → U₁) →ₘₗ[k] S} {Δ₂ : (Fin d → U₂) →ₘₗ[k] S}
    {Θ₁ : (Fin d → V₁) →ₘₗ[k] T} {Θ₂ : (Fin d → V₂) →ₘₗ[k] T}
    (h₁ : IsIsomorphicWith ψ Δ₁ Θ₁) (h₂ : IsIsomorphicWith ψ Δ₂ Θ₂) :
    IsIsomorphicWith ψ (outerDirectSum Δ₁ Δ₂) (outerDirectSum Θ₁ Θ₂) := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨φ₁.prodCongr φ₂, fun u ↦ ?_⟩
  rw [outerDirectSum_apply, _root_.map_add, hφ₁ (Prod.fst ∘ u), hφ₂ (Prod.snd ∘ u),
    outerDirectSum_apply]; rfl
theorem IsFormSymmetricallyEquivalent.outerDirectSum
    {Δ₁ : (Fin d → U₁) →ₘₗ[k] T} {Δ₂ : (Fin d → U₂) →ₘₗ[k] T}
    {Θ₁ : (Fin d → V₁) →ₘₗ[k] T} {Θ₂ : (Fin d → V₂) →ₘₗ[k] T}
    (h₁ : IsFormSymmetricallyEquivalent Δ₁ Θ₁) (h₂ : IsFormSymmetricallyEquivalent Δ₂ Θ₂) :
    IsFormSymmetricallyEquivalent (outerDirectSum Δ₁ Δ₂) (outerDirectSum Θ₁ Θ₂) :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr (IsSymmetricallyEquivalentWith.outerDirectSum
    (isFormSymmetricallyEquivalent_iff_with_refl.mp h₁)
    (isFormSymmetricallyEquivalent_iff_with_refl.mp h₂))
theorem IsCongruent.outerDirectSum
    {Δ₁ : (Fin d → U₁) →ₘₗ[k] T} {Δ₂ : (Fin d → U₂) →ₘₗ[k] T}
    {Θ₁ : (Fin d → V₁) →ₘₗ[k] T} {Θ₂ : (Fin d → V₂) →ₘₗ[k] T}
    (h₁ : IsCongruent Δ₁ Θ₁) (h₂ : IsCongruent Δ₂ Θ₂) :
    IsCongruent (outerDirectSum Δ₁ Δ₂) (outerDirectSum Θ₁ Θ₂) :=
  isCongruent_iff_with_refl.mpr (IsIsomorphicWith.outerDirectSum
    (isCongruent_iff_with_refl.mp h₁) (isCongruent_iff_with_refl.mp h₂))
end DirectSumCompat

section PiDirectSumCompat
variable {ι : Type*} [Fintype ι] {U_f V_f : ι → Type*}
  [∀ j, AddCommMonoid (U_f j)] [∀ j, Module k (U_f j)]
  [∀ j, AddCommMonoid (V_f j)] [∀ j, Module k (V_f j)]

theorem IsSymmetricallyEquivalentWith.piDirectSum {ψ : S ≃ₗ[k] T}
    {Δ : ∀ j, (Fin d → U_f j) →ₘₗ[k] S} {Θ : ∀ j, (Fin d → V_f j) →ₘₗ[k] T}
    (h : ∀ j, IsSymmetricallyEquivalentWith ψ (Δ j) (Θ j)) :
    IsSymmetricallyEquivalentWith ψ (piDirectSum U_f Δ) (piDirectSum V_f Θ) := by
  choose φ hφ using h
  refine ⟨fun i ↦ LinearEquiv.piCongrRight fun j ↦ φ j i, fun σ u ↦ ?_⟩
  rw [piDirectSum_apply, _root_.map_sum, piDirectSum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hφ j σ (fun r ↦ u r j)
theorem IsIsomorphicWith.piDirectSum {ψ : S ≃ₗ[k] T}
    {Δ : ∀ j, (Fin d → U_f j) →ₘₗ[k] S} {Θ : ∀ j, (Fin d → V_f j) →ₘₗ[k] T}
    (h : ∀ j, IsIsomorphicWith ψ (Δ j) (Θ j)) :
    IsIsomorphicWith ψ (piDirectSum U_f Δ) (piDirectSum V_f Θ) := by
  choose φ hφ using h
  refine ⟨LinearEquiv.piCongrRight φ, fun u ↦ ?_⟩
  rw [piDirectSum_apply, _root_.map_sum, piDirectSum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hφ j (fun r ↦ u r j)
theorem IsFormSymmetricallyEquivalent.piDirectSum
    {Δ : ∀ j, (Fin d → U_f j) →ₘₗ[k] T} {Θ : ∀ j, (Fin d → V_f j) →ₘₗ[k] T}
    (h : ∀ j, IsFormSymmetricallyEquivalent (Δ j) (Θ j)) :
    IsFormSymmetricallyEquivalent (piDirectSum U_f Δ) (piDirectSum V_f Θ) :=
  isFormSymmetricallyEquivalent_iff_with_refl.mpr
    (IsSymmetricallyEquivalentWith.piDirectSum fun j ↦
      isFormSymmetricallyEquivalent_iff_with_refl.mp (h j))
theorem IsCongruent.piDirectSum
    {Δ : ∀ j, (Fin d → U_f j) →ₘₗ[k] T} {Θ : ∀ j, (Fin d → V_f j) →ₘₗ[k] T}
    (h : ∀ j, IsCongruent (Δ j) (Θ j)) :
    IsCongruent (piDirectSum U_f Δ) (piDirectSum V_f Θ) :=
  isCongruent_iff_with_refl.mpr
    (IsIsomorphicWith.piDirectSum fun j ↦ isCongruent_iff_with_refl.mp (h j))
end PiDirectSumCompat
end Definitions

/-! ### 2. Slot-ratio center units and isomorphism of centers -/

section SlotRatios

variable {k U V S T : Type*} {d : ℕ} [CommSemiring k]
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
  [AddCommMonoid S] [Module k S] [AddCommMonoid T] [Module k T]
  {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} {ψ : S ≃ₗ[k] T} {φ : Fin d → (U ≃ₗ[k] V)}

/-- Without nondegeneracy, if `φ : Fin d → (U ≃ₗ[k] V)` and `ψ : S ≃ₗ[k] T` witness symmetric
equivalence between `Δ` and `Θ`, then every pairwise transition `(φ k_idx)⁻¹ ∘ (φ l_idx)` lies in
`centerSubmodule Δ`. -/
theorem trans_symm_mem_centerSubmodule
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx l_idx : Fin d) :
    ((φ l_idx).trans (φ k_idx).symm).toLinearMap ∈ centerSubmodule Δ := by
  rw [mem_centerSubmodule_iff]
  intro i j u
  rcases eq_or_ne i j with rfl | hij; · rfl
  rcases eq_or_ne k_idx l_idx with rfl | hkl
  · have hid (x : U) : ((φ k_idx).trans (φ k_idx).symm).toLinearMap x = x := by simp
    rw [hid, hid, Function.update_eq_self, Function.update_eq_self]
  · obtain ⟨σ, hσi, hσj⟩ := exists_perm_apply_eq_of_ne hij hkl
    let σ' : Equiv.Perm (Fin d) := (Equiv.swap i j).trans σ
    apply ψ.injective; rw [hφ σ, hφ σ']
    refine congrArg Θ (funext fun r ↦ ?_)
    rcases eq_or_ne r i with rfl | hri; · simp [σ', hij, hσi, hσj]
    rcases eq_or_ne r j with rfl | hrj; · simp [σ', hri, hσi, hσj]
    simp [σ', hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]

theorem symm_comp_mem_centerSubmodule
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx l_idx : Fin d) :
    (φ k_idx).symm.toLinearMap ∘ₗ (φ l_idx).toLinearMap ∈ centerSubmodule Δ :=
  trans_symm_mem_centerSubmodule hφ k_idx l_idx

/-- Pairwise transition `(φ k_idx) ∘ (φ l_idx)⁻¹` lies in `centerSubmodule Θ`. -/
theorem symm_trans_mem_centerSubmodule
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx l_idx : Fin d) : ((φ l_idx).symm.trans (φ k_idx)).toLinearMap ∈ centerSubmodule Θ := by
  let φ' : Fin d → (V ≃ₗ[k] U) := fun r ↦ (φ r).symm
  have hsymm : ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → V),
      ψ.symm (Θ v) = Δ (fun i ↦ φ' (σ i) (v i)) := fun σ v ↦
    ψ.injective (by rw [ψ.apply_symm_apply, hφ σ]; simp [φ'])
  exact trans_symm_mem_centerSubmodule hsymm k_idx l_idx

theorem comp_symm_mem_centerSubmodule
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx l_idx : Fin d) :
    (φ k_idx).toLinearMap ∘ₗ (φ l_idx).symm.toLinearMap ∈ centerSubmodule Θ :=
  symm_trans_mem_centerSubmodule hφ k_idx l_idx

/-- For `3 ≤ d`, the slot-ratio `(φ i) ∘ (φ j)⁻¹` defines a unit in `center Θ hd`. -/
def slotRatioCenterUnit (hd : 3 ≤ d)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun r ↦ φ (σ r) (u r)))
    (i j : Fin d) : (center Θ hd)ˣ where
  val := ⟨((φ j).symm.trans (φ i)).toLinearMap,
    mem_center_iff_mem_centerSubmodule.mpr (symm_trans_mem_centerSubmodule hφ i j)⟩
  inv := ⟨((φ i).symm.trans (φ j)).toLinearMap,
    mem_center_iff_mem_centerSubmodule.mpr (symm_trans_mem_centerSubmodule hφ j i)⟩
  val_inv := Subtype.ext <| LinearMap.ext fun v ↦ by simp
  inv_val := Subtype.ext <| LinearMap.ext fun v ↦ by simp

theorem slotRatioCenterUnit_def (hd : 3 ≤ d)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun r ↦ φ (σ r) (u r)))
    (i j : Fin d) : (((slotRatioCenterUnit hd hφ i j : (center Θ hd)ˣ) : center Θ hd) :
      Module.End k V) = ((φ j).symm.trans (φ i)).toLinearMap := rfl

@[simp, grind =] theorem slotRatioCenterUnit_apply (hd : 3 ≤ d)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun r ↦ φ (σ r) (u r)))
    (i j : Fin d) (v : V) : (((slotRatioCenterUnit hd hφ i j : (center Θ hd)ˣ) : center Θ hd) :
      Module.End k V) v = φ i ((φ j).symm v) := rfl

@[simp, grind =] theorem slotRatioCenterUnit_inv_apply (hd : 3 ≤ d)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun r ↦ φ (σ r) (u r)))
    (i j : Fin d) (v : V) : ((((slotRatioCenterUnit hd hφ i j)⁻¹ : (center Θ hd)ˣ) : center Θ hd) :
      Module.End k V) v = φ j ((φ i).symm v) := rfl

@[simp] theorem slotRatioCenterUnit_self (hd : 3 ≤ d)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun r ↦ φ (σ r) (u r)))
    (i : Fin d) : slotRatioCenterUnit hd hφ i i = 1 := by ext v; simp

/-- Expresses `(φ i).toLinearMap` as `slotRatioCenterUnit hd hφ i j` composed with `φ j`. -/
theorem toLinearMap_eq_slotRatioCenterUnit_comp (hd : 3 ≤ d)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun r ↦ φ (σ r) (u r)))
    (i j : Fin d) : (φ i).toLinearMap =
      (((slotRatioCenterUnit hd hφ i j : (center Θ hd)ˣ) : center Θ hd) : Module.End k V) ∘ₗ
        (φ j).toLinearMap := by ext u; simp
end SlotRatios

section CenterIso
variable {k U V S T : Type*} {d : ℕ} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

section WithWitness
variable {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
  {ψ : S ≃ₗ[k] T} {φ : Fin d → (U ≃ₗ[k] V)}

/-- When `Δ` is jointly nondegenerate (`3 ≤ d`), `(φ k_idx).conj α.1` is independent of `k_idx`. -/
theorem conj_eq_of_mem_center_of_symmetricallyEquivalent (hd : 3 ≤ d) (hΔ : IsJointNondegenerate Δ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (α : center Δ hd) (k_idx l_idx : Fin d) : (φ k_idx).conj α.1 = (φ l_idx).conj α.1 := by
  let γ : Module.End k U := ((φ l_idx).trans (φ k_idx).symm).toLinearMap
  have hγ : γ ∈ center Δ hd :=
    mem_center_iff_mem_centerSubmodule.mpr (trans_symm_mem_centerSubmodule hφ k_idx l_idx)
  ext v
  have hv := DFunLike.congr_fun (mul_comm_of_mem_center hd hΔ α.2 hγ) ((φ l_idx).symm v)
  simp only [mul_apply_eq_comp, γ, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] at hv
  calc ((φ k_idx).conj α.1) v = φ k_idx (α.1 ((φ k_idx).symm v)) := by simp [LinearEquiv.conj_apply]
    _ = φ k_idx ((φ k_idx).symm (φ l_idx (α.1 ((φ l_idx).symm v)))) := by rw [hv]
    _ = ((φ l_idx).conj α.1) v := by simp [LinearEquiv.conj_apply]

/-- When `Δ` is jointly nondegenerate (`3 ≤ d`), `(φ k_idx).conj α.1 ∈ center Θ hd`. -/
theorem conj_mem_center_of_symmetricallyEquivalent (hd : 3 ≤ d) (hΔ : IsJointNondegenerate Δ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) (α : center Δ hd) : (φ k_idx).conj α.1 ∈ center Θ hd := by
  rw [mem_center_iff]; intro i j v
  rcases eq_or_ne i j with rfl | hij; · rfl
  obtain ⟨l_idx, hkl⟩ : ∃ l_idx : Fin d, k_idx ≠ l_idx := by
    by_cases hk0 : k_idx = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by simp [hk0]⟩
    · exact ⟨⟨0, by omega⟩, hk0⟩
  obtain ⟨σ, hσi, hσj⟩ := exists_perm_apply_eq_of_ne hij hkl
  let u : Fin d → U := fun r ↦ (φ (σ r)).symm (v r)
  have hupd_i : (fun r ↦ φ (σ r) (Function.update u i (α.1 (u i)) r)) =
      Function.update v i (((φ k_idx).conj α.1) (v i)) := by
    ext r; rcases eq_or_ne r i with rfl | hri <;>
      [simp [u, hσi, LinearEquiv.conj_apply]; simp [u, hri]]
  have hupd_j : (fun r ↦ φ (σ r) (Function.update u j (α.1 (u j)) r)) =
      Function.update v j (((φ k_idx).conj α.1) (v j)) := by
    rw [conj_eq_of_mem_center_of_symmetricallyEquivalent hd hΔ hφ α k_idx l_idx]
    ext r; rcases eq_or_ne r j with rfl | hrj <;>
      [simp [u, hσj, LinearEquiv.conj_apply]; simp [u, hrj]]
  rw [← hupd_i, ← hφ σ, mem_center_iff.mp α.2 i j u, hφ σ, hupd_j]

/-- Symmetric-direction counterpart of `conj_mem_center_of_symmetricallyEquivalent`. -/
theorem symm_conj_mem_center_of_symmetricallyEquivalent (hd : 3 ≤ d) (hΘ : IsJointNondegenerate Θ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) (β : center Θ hd) : (φ k_idx).symm.conj β.1 ∈ center Δ hd := by
  let φ' : Fin d → (V ≃ₗ[k] U) := fun r ↦ (φ r).symm
  have hsymm : ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → V),
      ψ.symm (Θ v) = Δ (fun i ↦ φ' (σ i) (v i)) := fun σ v ↦
    ψ.injective (by rw [ψ.apply_symm_apply, hφ σ]; simp [φ'])
  exact conj_mem_center_of_symmetricallyEquivalent hd hΘ hsymm k_idx β

/-- `k`-algebra isomorphism `center Δ hd ≃ₐ[k] center Θ hd` induced by `hφ` (`3 ≤ d`). -/
def centerEquivOfSymmetricallyEquivalent (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i))) :
    center Δ hd ≃ₐ[k] center Θ hd where
  toFun α := ⟨(φ ⟨0, by omega⟩).conj α.1,
    conj_mem_center_of_symmetricallyEquivalent hd hΔ hφ ⟨0, by omega⟩ α⟩
  invFun β := ⟨(φ ⟨0, by omega⟩).symm.conj β.1,
    symm_conj_mem_center_of_symmetricallyEquivalent hd hΘ hφ ⟨0, by omega⟩ β⟩
  left_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  right_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  map_mul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]
  commutes' _ := Subtype.ext <| LinearMap.ext fun _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one, LinearEquiv.conj_apply]

@[simp] theorem coe_centerEquivOfSymmetricallyEquivalent_apply (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (α : center Δ hd) : ((centerEquivOfSymmetricallyEquivalent hd hΔ hΘ hφ α : center Θ hd) :
      Module.End k V) = (φ ⟨0, by omega⟩).conj α.1 := rfl
theorem coe_centerEquivOfSymmetricallyEquivalent_apply_eq_conj (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (α : center Δ hd) (k_idx : Fin d) :
    ((centerEquivOfSymmetricallyEquivalent hd hΔ hΘ hφ α : center Θ hd) : Module.End k V) =
      (φ k_idx).conj α.1 :=
  conj_eq_of_mem_center_of_symmetricallyEquivalent hd hΔ hφ α ⟨0, by omega⟩ k_idx
@[simp] theorem coe_centerEquivOfSymmetricallyEquivalent_symm_apply (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (β : center Θ hd) : (((centerEquivOfSymmetricallyEquivalent hd hΔ hΘ hφ).symm β :
      center Δ hd) : Module.End k U) = (φ ⟨0, by omega⟩).symm.conj β.1 := rfl
end WithWitness

/-- Jointly nondegenerate symmetrically equivalent `d`-linear maps (`3 ≤ d`) have isomorphic center
`k`-algebras. -/
theorem nonempty_center_algEquiv_of_isSymmetricallyEquivalent
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (h : IsSymmetricallyEquivalent Δ Θ) : Nonempty (center Δ hd ≃ₐ[k] center Θ hd) :=
  let ⟨_, _, hφ⟩ := h; ⟨centerEquivOfSymmetricallyEquivalent hd hΔ hΘ hφ⟩

/-- Specialization of `nonempty_center_algEquiv_of_isSymmetricallyEquivalent` to `d`-linear forms
(`S = T = k`) under fixed-target symmetric equivalence. -/
theorem form_nonempty_center_algEquiv_of_isFormSymmetricallyEquivalent
    {Δ : (Fin d → U) →ₘₗ[k] k} {Θ : (Fin d → V) →ₘₗ[k] k} (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (h : IsFormSymmetricallyEquivalent Δ Θ) : Nonempty (center Δ hd ≃ₐ[k] center Θ hd) :=
  nonempty_center_algEquiv_of_isSymmetricallyEquivalent hd hΔ hΘ h.isSymmetricallyEquivalent
end CenterIso

/-! ### 3. Radical preservation and Krull–Schmidt symmetric equivalence -/

section RadicalPreservation

variable {k U V S T : Type*} {d : ℕ} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

section WithWitness

variable {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
  {ψ : S ≃ₗ[k] T} {φ : Fin d → (U ≃ₗ[k] V)}

private theorem mem_jointRadical_of_symmetricallyEquivalent
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) {x : U} (hx : x ∈ jointRadical Δ) : φ k_idx x ∈ jointRadical Θ := by
  rw [mem_jointRadical_iff_update] at hx ⊢
  intro i v
  let σ : Equiv.Perm (Fin d) := Equiv.swap i k_idx
  let u : Fin d → U := fun r ↦ (φ (σ r)).symm (v r)
  have hupd : (fun r ↦ φ (σ r) (Function.update u i x r)) = Function.update v i (φ k_idx x) := by
    ext r; rcases eq_or_ne r i with rfl | hri <;> simp [σ, u, *]
  rw [← hupd, ← hφ σ, hx i u, _root_.map_zero]

/-- Domain equivalences `φ k_idx` preserve joint-radical membership:
`φ k_idx x ∈ jointRadical Θ ↔ x ∈ jointRadical Δ`. -/
theorem mem_jointRadical_iff_of_symmetricallyEquivalent
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) (x : U) : φ k_idx x ∈ jointRadical Θ ↔ x ∈ jointRadical Δ := by
  refine ⟨fun hx ↦ ?_, mem_jointRadical_of_symmetricallyEquivalent hφ k_idx⟩
  let φ' : Fin d → (V ≃ₗ[k] U) := fun r ↦ (φ r).symm
  have hsymm : ∀ (σ : Equiv.Perm (Fin d)) (v : Fin d → V),
      ψ.symm (Θ v) = Δ (fun i ↦ φ' (σ i) (v i)) := fun σ v ↦
    ψ.injective (by rw [ψ.apply_symm_apply, hφ σ]; simp [φ'])
  simpa [φ'] using mem_jointRadical_of_symmetricallyEquivalent hsymm k_idx hx

/-- Every domain equivalence `φ k_idx` maps `jointRadical Δ` onto `jointRadical Θ`. -/
theorem map_jointRadical_of_symmetricallyEquivalent
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) : (jointRadical Δ).map (φ k_idx).toLinearMap = jointRadical Θ := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun ⟨u, hu, huv⟩ ↦
      huv ▸ (mem_jointRadical_iff_of_symmetricallyEquivalent hφ k_idx u).2 hu,
    fun hv ↦ ⟨(φ k_idx).symm v, ?_, (φ k_idx).apply_symm_apply v⟩⟩
  exact (mem_jointRadical_iff_of_symmetricallyEquivalent hφ k_idx _).1 (by simpa using hv)

/-- Restriction of `φ k_idx` to `jointRadical Δ ≃ₗ[k] jointRadical Θ`. -/
def jointRadicalEquivOfSymmetricallyEquivalent
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) : jointRadical Δ ≃ₗ[k] jointRadical Θ :=
  ((φ k_idx).submoduleMap (jointRadical Δ)).trans
    (LinearEquiv.ofEq _ _ (map_jointRadical_of_symmetricallyEquivalent hφ k_idx))

@[simp] theorem coe_jointRadicalEquivOfSymmetricallyEquivalent_apply
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) (x : jointRadical Δ) :
    (jointRadicalEquivOfSymmetricallyEquivalent hφ k_idx x : V) = φ k_idx x := rfl

/-- Descent of `φ k_idx` to `(U ⧸ jointRadical Δ) ≃ₗ[k] (V ⧸ jointRadical Θ)`. -/
def quotientJointRadicalEquivOfSymmetricallyEquivalent
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) : (U ⧸ jointRadical Δ) ≃ₗ[k] (V ⧸ jointRadical Θ) :=
  Submodule.Quotient.equiv (jointRadical Δ) (jointRadical Θ) (φ k_idx)
    (map_jointRadical_of_symmetricallyEquivalent hφ k_idx)

@[simp] theorem quotientJointRadicalEquivOfSymmetricallyEquivalent_mk
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (k_idx : Fin d) (u : U) :
    quotientJointRadicalEquivOfSymmetricallyEquivalent hφ k_idx (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (φ k_idx u) := rfl
end WithWitness

/-- For `1 ≤ d`, symmetric equivalence preserves joint nondegeneracy. -/
theorem IsSymmetricallyEquivalent.isJointNondegenerate_iff (hd : 1 ≤ d)
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} (h : IsSymmetricallyEquivalent Δ Θ) :
    IsJointNondegenerate Δ ↔ IsJointNondegenerate Θ := by
  refine ⟨fun hΔ ↦ ?_, fun hΘ ↦ ?_⟩
  · obtain ⟨_, _, hφ⟩ := h
    rw [isJointNondegenerate_def, ← map_jointRadical_of_symmetricallyEquivalent hφ ⟨0, hd⟩,
      hΔ, Submodule.map_bot]
  · obtain ⟨_, _, hφ'⟩ := h.symm
    rw [isJointNondegenerate_def, ← map_jointRadical_of_symmetricallyEquivalent hφ' ⟨0, hd⟩,
      hΘ, Submodule.map_bot]

/-- Symmetric equivalence with respect to `ψ` descends to `quotientJointRadical`. -/
theorem IsSymmetricallyEquivalentWith.quotientJointRadical {ψ : S ≃ₗ[k] T}
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    IsSymmetricallyEquivalentWith ψ (quotientJointRadical Δ) (quotientJointRadical Θ) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun k_idx ↦ quotientJointRadicalEquivOfSymmetricallyEquivalent hφ k_idx, fun σ q ↦ ?_⟩
  choose u hu using fun i ↦ (jointRadical Δ).mkQ_surjective (q i)
  rw [show q = fun i ↦ Submodule.Quotient.mk (u i) from funext fun i ↦ (hu i).symm,
    quotientJointRadical_apply, hφ σ u]
  simp only [quotientJointRadicalEquivOfSymmetricallyEquivalent_mk, quotientJointRadical_apply]

theorem IsSymmetricallyEquivalent.quotientJointRadical
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} (h : IsSymmetricallyEquivalent Δ Θ) :
    IsSymmetricallyEquivalent
      (Papers.arxiv_2110_07915.quotientJointRadical Δ)
      (Papers.arxiv_2110_07915.quotientJointRadical Θ) :=
  let ⟨_, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h
  hψ.quotientJointRadical.isSymmetricallyEquivalent

/-- Restrictions of symmetrically equivalent maps to complements of their joint radicals remain
symmetrically equivalent with respect to `ψ`. -/
theorem IsSymmetricallyEquivalentWith.restrictSubmodule_of_isCompl_jointRadical
    {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    {U' : Submodule k U} {V' : Submodule k V}
    (hU' : IsCompl (jointRadical Δ) U') (hV' : IsCompl (jointRadical Θ) V')
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    IsSymmetricallyEquivalentWith ψ (restrictSubmodule Δ U') (restrictSubmodule Θ V') := by
  have hU_quot : IsIsomorphicWith (LinearEquiv.refl k S)
      (restrictSubmodule Δ U') (Papers.arxiv_2110_07915.quotientJointRadical Δ) :=
    ⟨((jointRadical Δ).quotientEquivOfIsCompl U' hU').symm, fun _ ↦ by simp⟩
  have hV_quot : IsIsomorphicWith (LinearEquiv.refl k T)
      (restrictSubmodule Θ V') (Papers.arxiv_2110_07915.quotientJointRadical Θ) :=
    ⟨((jointRadical Θ).quotientEquivOfIsCompl V' hV').symm, fun _ ↦ by simp⟩
  exact hU_quot.isSymmetricallyEquivalentWith.trans
    (h.quotientJointRadical.trans hV_quot.symm.isSymmetricallyEquivalentWith)
end RadicalPreservation

section KrullSchmidtNondegenerate
variable {k U V S T : Type*} {d : ℕ} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}

private theorem map_range_center_eq_range_centerEquiv {φ : Fin d → (U ≃ₗ[k] V)} (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (e : center Δ hd) (k_idx : Fin d) : (LinearMap.range e.1).map (φ k_idx).toLinearMap =
      LinearMap.range (centerEquivOfSymmetricallyEquivalent hd hΔ hΘ hφ e).1 := by
  rw [coe_centerEquivOfSymmetricallyEquivalent_apply_eq_conj hd hΔ hΘ hφ e k_idx]; ext v
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, LinearEquiv.conj_apply]
  exact ⟨fun ⟨u, ⟨x, hxe⟩, huv⟩ ↦ ⟨φ k_idx x, by simpa [hxe] using huv⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.1 ((φ k_idx).symm y), ⟨_, rfl⟩, hy⟩⟩

/-- **Nondegenerate Krull–Schmidt symmetric-equivalence theorem**: jointly nondegenerate
symmetrically equivalent maps (`3 ≤ d`) have bijective indecomposable decompositions with
summandwise symmetric equivalence with respect to `ψ`. -/
theorem exists_equiv_isSymmetricallyEquivalentWith_of_isIndecomposable
    {ι κ : Type*} [Finite ι] [Finite κ] (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    {W_U : ι → Submodule k U} {W_V : κ → Submodule k V}
    (hWU : IsDirectSumDecomposition Δ W_U) (hWV : IsDirectSumDecomposition Θ W_V)
    (hindU : ∀ i, IsIndecomposable (restrictSubmodule Δ (W_U i)))
    (hindV : ∀ j, IsIndecomposable (restrictSubmodule Θ (W_V j)))
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    ∃ τ : ι ≃ κ, ∀ i, IsSymmetricallyEquivalentWith ψ
      (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V (τ i))) := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  obtain ⟨φ, hφ⟩ := h
  let Φ : center Δ hd ≃ₐ[k] center Θ hd := centerEquivOfSymmetricallyEquivalent hd hΔ hΘ hφ
  let eU : ι → center Δ hd := hWU.1.centerIdempotent hd
  have heU : CompleteOrthogonalIdempotents eU :=
    hWU.1.completeOrthogonalIdempotents_centerIdempotent hd
  have hprimU (i : ι) : TauCeti.IsPrimitiveIdempotent (eU i) :=
    (hWU.1.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent hd hΔ i).mp (hindU i)
  let eV' : ι → center Θ hd := fun i ↦ Φ (eU i)
  have hprimV' (i : ι) : TauCeti.IsPrimitiveIdempotent (eV' i) := (hprimU i).map Φ.toRingEquiv
  let Wpkg := (directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd).symm
    ⟨eV', heU.map Φ.toRingHom, fun i ↦ (hprimV' i).ne_zero⟩
  have hindV' (i : ι) : IsIndecomposable (restrictSubmodule Θ (Wpkg.1 i)) := by
    rw [Wpkg.2.1.isIndecomposable_restrictSubmodule_iff_isPrimitiveIdempotent hd hΘ i]
    have he_eq : Wpkg.2.1.centerIdempotent hd = eV' := by
      change ((directSumDecompositionEquivCompleteOrthogonalIdempotents Θ hd) Wpkg).1 = eV'
      rw [Equiv.apply_symm_apply]
    simpa [he_eq] using hprimV' i
  obtain ⟨τ, hτ⟩ := exists_equiv_eq_of_isDirectSumDecomposition_isIndecomposable hd hΘ
    Wpkg.2 hWV hindV' hindV
  refine ⟨τ, fun i ↦ ?_⟩
  have hmap (k_idx : Fin d) : (W_U i).map (φ k_idx).toLinearMap = W_V (τ i) := by
    have hrU : W_U i = LinearMap.range (eU i).1 := (hWU.1.range_projection i).symm
    have hrV : Wpkg.1 i = LinearMap.range (eV' i).1 := rfl
    rw [hrU, map_range_center_eq_range_centerEquiv hd hΔ hΘ hφ (eU i) k_idx, ← hrV, hτ i]
  refine ⟨fun k_idx ↦ ((φ k_idx).submoduleMap (W_U i)).trans (LinearEquiv.ofEq _ _ (hmap k_idx)),
    fun σ u ↦ ?_⟩
  rw [restrictSubmodule_apply, hφ σ (fun r ↦ (u r : U)), restrictSubmodule_apply]; rfl

/-- Variable-target counterpart of
`exists_equiv_isSymmetricallyEquivalentWith_of_isIndecomposable`. -/
theorem exists_equiv_isSymmetricallyEquivalent_of_isIndecomposable
    {ι κ : Type*} [Finite ι] [Finite κ] (hd : 3 ≤ d)
    (hΔ : IsJointNondegenerate Δ) (hΘ : IsJointNondegenerate Θ)
    {W_U : ι → Submodule k U} {W_V : κ → Submodule k V}
    (hWU : IsDirectSumDecomposition Δ W_U) (hWV : IsDirectSumDecomposition Θ W_V)
    (hindU : ∀ i, IsIndecomposable (restrictSubmodule Δ (W_U i)))
    (hindV : ∀ j, IsIndecomposable (restrictSubmodule Θ (W_V j)))
    (h : IsSymmetricallyEquivalent Δ Θ) :
    ∃ τ : ι ≃ κ, ∀ i, IsSymmetricallyEquivalent
      (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V (τ i))) := by
  obtain ⟨ψ, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h
  obtain ⟨τ, hτ⟩ := exists_equiv_isSymmetricallyEquivalentWith_of_isIndecomposable
    hd hΔ hΘ hWU hWV hindU hindV hψ
  exact ⟨τ, fun i ↦ (hτ i).isSymmetricallyEquivalent⟩
end KrullSchmidtNondegenerate

/-! ### 4. Repaired decomposition uniqueness and existence under symmetric equivalence -/

section ZeroAndIndecomposableField
variable {k U V S T : Type*} {d : ℕ} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}

private theorem eq_jointRadical_of_isBinaryDirectSum_eq_zero_isJointNondegenerate
    {M P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {M₀ M' : Submodule k M} (hd : 1 ≤ d)
    (hBin : IsBinaryDirectSum Ξ M₀ M') (hM0 : restrictSubmodule Ξ M₀ = 0)
    (hnd : IsJointNondegenerate (restrictSubmodule Ξ M')) :
    M₀ = jointRadical Ξ := by
  have hle : M₀ ≤ jointRadical Ξ := fun x hx ↦ mem_jointRadical_iff_update.mpr fun r v ↦ by
    have hsplit (t : Fin d) : ∃ p : M × M, p.1 ∈ M₀ ∧ p.2 ∈ M' ∧ p.1 + p.2 = v t := by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hBin.1.sup_eq_top ▸ Submodule.mem_top)
      exact ⟨(a, b), ha, hb, hab⟩
    choose p hp0 hp' hpsum using hsplit
    let u₀ : Fin d → M := Function.update (fun t ↦ (p t).1) r x
    let u' : Fin d → M := Function.update (fun t ↦ (p t).2) r 0
    have hsum : u₀ + u' = Function.update v r x := by
      ext t
      rcases eq_or_ne t r with rfl | htr <;> [simp [u₀, u']; simpa [u₀, u', htr] using hpsum t]
    have hu₀_mem (t : Fin d) : u₀ t ∈ M₀ := by
      rcases eq_or_ne t r with rfl | htr <;> [simp [u₀, hx]; simp [u₀, hp0 t, htr]]
    have hu'_mem (t : Fin d) : u' t ∈ M' := by
      rcases eq_or_ne t r with rfl | htr <;> [simp [u']; simp [u', hp' t, htr]]
    rw [← hsum, hBin.map_add hd hu₀_mem hu'_mem]
    have hz1 : Ξ u₀ = (restrictSubmodule Ξ M₀) (fun t ↦ ⟨u₀ t, hu₀_mem t⟩) := rfl
    rw [hz1, hM0, zero_apply, Ξ.map_coord_zero r (by simp [u']), add_zero]
  refine le_antisymm hle fun z hz ↦ ?_
  obtain ⟨x₀, hx₀, x', hx', hsum⟩ :=
    Submodule.mem_sup.mp (hBin.1.sup_eq_top ▸ Submodule.mem_top : z ∈ _)
  have hx'_rad : x' ∈ jointRadical Ξ :=
    eq_sub_of_add_eq' hsum ▸ (jointRadical Ξ).sub_mem hz (hle hx₀)
  have hx'_zero : (⟨x', hx'⟩ : M') = 0 := isJointNondegenerate_iff.mp hnd ⟨x', hx'⟩ fun r w ↦ by
    have hupd : (fun t ↦ (Function.update w r ⟨x', hx'⟩ t : M)) =
        Function.update (fun t ↦ (w t : M)) r x' := by
      ext t; rcases eq_or_ne t r with rfl | htr <;> simp [*]
    rw [restrictSubmodule_apply, hupd]
    exact mem_jointRadical_iff_update.mp hx'_rad r (fun t ↦ (w t : M))
  have hx'0 : x' = 0 := congrArg Subtype.val hx'_zero
  rw [← hsum, hx'0, add_zero]; exact hx₀

private def submoduleComapSubtypeEquiv {M : Type*} [AddCommGroup M] [Module k M]
    {M' W : Submodule k M} (hW : W ≤ M') : W.comap M'.subtype ≃ₗ[k] W :=
  { toFun := fun x ↦ ⟨(x : M), x.2⟩, invFun := fun y ↦ ⟨⟨(y : M), hW y.2⟩, y.2⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private theorem optionSplitting_reduction {M P ι : Type*} [Finite ι]
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {M₀ : Submodule k M} {W : ι → Submodule k M} (hd : 2 ≤ d)
    (hSplit : IsOrthogonalSplitting Ξ (fun x : Option ι ↦ Option.elim x M₀ W))
    (hM0 : restrictSubmodule Ξ M₀ = 0)
    (hind : ∀ i, IsIndecomposable (restrictSubmodule Ξ (W i)))
    (hne : ∀ i, restrictSubmodule Ξ (W i) ≠ 0) :
    let M' : Submodule k M := ⨆ i, W i
    let W' : ι → Submodule k M' := fun i ↦ (W i).comap M'.subtype
    M₀ = jointRadical Ξ ∧ IsCompl M₀ M' ∧ IsJointNondegenerate (restrictSubmodule Ξ M') ∧
      IsDirectSumDecomposition (restrictSubmodule Ξ M') W' ∧
      ∀ i, IsIndecomposable (restrictSubmodule (restrictSubmodule Ξ M') (W' i)) := by
  intro M' W'
  have hBin0 := hSplit.isBinaryDirectSum_iSup_ne (none : Option ι)
  have hiSup_eq : (⨆ (x : Option ι) (_ : x ≠ none), Option.elim x M₀ W) = M' :=
    le_antisymm (iSup₂_le fun x hx ↦ by
        cases x with | none => exact absurd rfl hx | some i => exact le_iSup W i)
      (iSup_le fun i ↦ le_iSup₂_of_le (a := W i) (some i) (Option.some_ne_none i) le_rfl)
  have hBin : IsBinaryDirectSum Ξ M₀ M' := by simpa only [Option.elim_none, hiSup_eq] using hBin0
  let eW (i : ι) : W' i ≃ₗ[k] W i := submoduleComapSubtypeEquiv (le_iSup W i)
  have hrest_eq (i : ι) : restrictSubmodule (restrictSubmodule Ξ M') (W' i) =
      (restrictSubmodule Ξ (W i)).compLinearMap (fun _ ↦ (eW i).toLinearMap) := by ext; rfl
  have hind' (i : ι) : IsIndecomposable (restrictSubmodule (restrictSubmodule Ξ M') (W' i)) := by
    rw [hrest_eq i, isIndecomposable_compLinearMap_equiv]; exact hind i
  have hnd'_i (i : ι) :
      IsJointNondegenerate (restrictSubmodule (restrictSubmodule Ξ M') (W' i)) := by
    rw [hrest_eq i, isJointNondegenerate_compLinearMap_equiv]
    exact ((hind i).isJointNondegenerate_or_eq_zero_and_finrank_eq_one (by omega)).resolve_right
      fun h ↦ hne i h.1
  have hindep' : iSupIndep W' := fun i ↦ Submodule.disjoint_def.mpr fun x hx hx' ↦ by
    have hmap_le : (⨆ (j : ι) (_ : j ≠ i), W' j).map M'.subtype ≤
        ⨆ (y : Option ι) (_ : y ≠ some i), Option.elim y M₀ W := by
      rw [Submodule.map_iSup]; refine iSup_le fun j ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hji ↦ ?_
      have hsub : (W' j).map M'.subtype ≤ W j := by rintro _ ⟨z, hz, rfl⟩; exact hz
      exact hsub.trans
        (le_iSup₂_of_le (a := W j) (some j) (Option.some_injective ι |>.ne hji) le_rfl)
    have hx_mem : (x : M) ∈ Option.elim (some i) M₀ W ⊓
        (⨆ (y : Option ι) (_ : y ≠ some i), Option.elim y M₀ W) := ⟨hx, hmap_le ⟨x, hx', rfl⟩⟩
    exact Subtype.ext ((Submodule.mem_bot k).mp ((hSplit.iSupIndep (some i)).eq_bot ▸ hx_mem))
  have htop' : ⨆ i, W' i = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hle : ⨆ i, W i ≤ (⨆ i, W' i).map M'.subtype :=
      iSup_le fun i y hy ↦ ⟨⟨y, le_iSup W i hy⟩, Submodule.mem_iSup_of_mem i hy, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hle x.2; exact Subtype.ext hzx ▸ hz
  have hSplit' : IsOrthogonalSplitting (restrictSubmodule Ξ M') W' :=
    ⟨⟨hindep', htop'⟩, fun v ⟨r, s, i, j, hij, hri, hsj⟩ ↦
      hSplit.map_eq_zero_of_ne (Option.some_injective ι |>.ne hij) hri hsj⟩
  have hDecomp' : IsDirectSumDecomposition (restrictSubmodule Ξ M') W' :=
    ⟨hSplit', fun i ↦ (eW i).symm.toEquiv.nontrivial_congr.mp (hind i).nontrivial⟩
  have hndM' : IsJointNondegenerate (restrictSubmodule Ξ M') :=
    (hSplit'.isJointNondegenerate_iff hd).mpr hnd'_i
  exact ⟨eq_jointRadical_of_isBinaryDirectSum_eq_zero_isJointNondegenerate
    (by omega) hBin hM0 hndM', hBin.1, hndM', hDecomp', hind'⟩

/-- **Uniqueness of zero-plus-nonzero-indecomposable decompositions** (fixed target `ψ`): over a
field `k` (`3 ≤ d`), orthogonal splittings into a zero summand and nonzero indecomposable summands
identify the zero summands with `jointRadical` and match nonzero summands up to `τ : ι ≃ κ`. -/
theorem exists_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable
    {ι κ : Type*} [Finite ι] [Finite κ] (hd : 3 ≤ d)
    {U₀ : Submodule k U} {W_U : ι → Submodule k U} {V₀ : Submodule k V} {W_V : κ → Submodule k V}
    (hSplitU : IsOrthogonalSplitting Δ (fun x : Option ι ↦ Option.elim x U₀ W_U))
    (hU0 : restrictSubmodule Δ U₀ = 0) (hindU : ∀ i, IsIndecomposable (restrictSubmodule Δ (W_U i)))
    (hneU : ∀ i, restrictSubmodule Δ (W_U i) ≠ 0)
    (hSplitV : IsOrthogonalSplitting Θ (fun y : Option κ ↦ Option.elim y V₀ W_V))
    (hV0 : restrictSubmodule Θ V₀ = 0) (hindV : ∀ j, IsIndecomposable (restrictSubmodule Θ (W_V j)))
    (hneV : ∀ j, restrictSubmodule Θ (W_V j) ≠ 0) (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    U₀ = jointRadical Δ ∧ V₀ = jointRadical Θ ∧ Nonempty (U₀ ≃ₗ[k] V₀) ∧
      IsIsomorphicWith ψ (restrictSubmodule Δ U₀) (restrictSubmodule Θ V₀) ∧
      ∃ τ : ι ≃ κ, ∀ i, IsSymmetricallyEquivalentWith ψ
        (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V (τ i))) := by
  obtain ⟨hU0_rad, hComplU, hndU', hDecompU', hindU'⟩ :=
    optionSplitting_reduction (by omega) hSplitU hU0 hindU hneU
  obtain ⟨hV0_rad, hComplV, hndV', hDecompV', hindV'⟩ :=
    optionSplitting_reduction (by omega) hSplitV hV0 hindV hneV
  obtain ⟨φ, hφ⟩ := h
  let e₀ : U₀ ≃ₗ[k] V₀ := (LinearEquiv.ofEq U₀ (jointRadical Δ) hU0_rad).trans
    ((jointRadicalEquivOfSymmetricallyEquivalent hφ ⟨0, by omega⟩).trans
      (LinearEquiv.ofEq (jointRadical Θ) V₀ hV0_rad.symm))
  obtain ⟨τ, hτ⟩ := exists_equiv_isSymmetricallyEquivalentWith_of_isIndecomposable
    hd hndU' hndV' hDecompU' hDecompV' hindU' hindV'
    (IsSymmetricallyEquivalentWith.restrictSubmodule_of_isCompl_jointRadical
      (hU0_rad ▸ hComplU) (hV0_rad ▸ hComplV) ⟨φ, hφ⟩)
  refine ⟨hU0_rad, hV0_rad, ⟨e₀⟩, ⟨e₀, fun _ ↦ by rw [hU0, hV0]; simp⟩, τ, fun i ↦ ?_⟩
  have h1 : IsIsomorphicWith (LinearEquiv.refl k S) (restrictSubmodule Δ (W_U i))
      (restrictSubmodule (restrictSubmodule Δ (⨆ l, W_U l))
        ((W_U i).comap (⨆ l, W_U l).subtype)) :=
    ⟨(submoduleComapSubtypeEquiv (le_iSup W_U i)).symm, fun _ ↦ rfl⟩
  have h2 : IsIsomorphicWith (LinearEquiv.refl k T)
      (restrictSubmodule (restrictSubmodule Θ (⨆ l, W_V l))
        ((W_V (τ i)).comap (⨆ l, W_V l).subtype)) (restrictSubmodule Θ (W_V (τ i))) :=
    ⟨submoduleComapSubtypeEquiv (le_iSup W_V (τ i)), fun _ ↦ rfl⟩
  exact h1.isSymmetricallyEquivalentWith.trans ((hτ i).trans h2.isSymmetricallyEquivalentWith)

/-- **Uniqueness of zero-plus-nonzero-indecomposable decompositions** (variable target): general
`[Finite ι] [Finite κ]` formulation over a field `k` (`3 ≤ d`). -/
theorem exists_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable
    {ι κ : Type*} [Finite ι] [Finite κ] (hd : 3 ≤ d)
    {U₀ : Submodule k U} {W_U : ι → Submodule k U} {V₀ : Submodule k V} {W_V : κ → Submodule k V}
    (hSplitU : IsOrthogonalSplitting Δ (fun x : Option ι ↦ Option.elim x U₀ W_U))
    (hU0 : restrictSubmodule Δ U₀ = 0) (hindU : ∀ i, IsIndecomposable (restrictSubmodule Δ (W_U i)))
    (hneU : ∀ i, restrictSubmodule Δ (W_U i) ≠ 0)
    (hSplitV : IsOrthogonalSplitting Θ (fun y : Option κ ↦ Option.elim y V₀ W_V))
    (hV0 : restrictSubmodule Θ V₀ = 0) (hindV : ∀ j, IsIndecomposable (restrictSubmodule Θ (W_V j)))
    (hneV : ∀ j, restrictSubmodule Θ (W_V j) ≠ 0) (h : IsSymmetricallyEquivalent Δ Θ) :
    U₀ = jointRadical Δ ∧ V₀ = jointRadical Θ ∧ Nonempty (U₀ ≃ₗ[k] V₀) ∧
      IsIsomorphic (restrictSubmodule Δ U₀) (restrictSubmodule Θ V₀) ∧
      ∃ τ : ι ≃ κ, ∀ i, IsSymmetricallyEquivalent
        (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V (τ i))) := by
  obtain ⟨ψ, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h
  obtain ⟨hU0_rad, hV0_rad, he₀, hiso0, τ, hτ⟩ :=
    exists_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable
      hd hSplitU hU0 hindU hneU hSplitV hV0 hindV hneV hψ
  exact ⟨hU0_rad, hV0_rad, he₀, hiso0.isIsomorphic, τ, fun i ↦ (hτ i).isSymmetricallyEquivalent⟩

private theorem isOrthogonalSplitting_option_of_fin_cons {M P : Type*} {r : ℕ}
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {M₀ : Submodule k M} {W : Fin r → Submodule k M}
    (h : IsOrthogonalSplitting Ξ (Fin.cons M₀ W)) :
    IsOrthogonalSplitting Ξ (fun x : Option (Fin r) ↦ Option.elim x M₀ W) := by
  have heq : (fun x : Option (Fin r) ↦ Option.elim x M₀ W) =
      Fin.cons M₀ W ∘ (finSuccEquiv r).symm := by ext x; cases x <;> simp
  exact heq ▸ (isOrthogonalSplitting_comp_equiv (finSuccEquiv r).symm (Fin.cons M₀ W)).mpr h

/-- `Fin r` / `Fin s` specialization of
`exists_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable` via `Fin.cons`. -/
theorem exists_fin_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable
    {r s : ℕ} (hd : 3 ≤ d) {U₀ : Submodule k U} {W_U : Fin r → Submodule k U}
    {V₀ : Submodule k V} {W_V : Fin s → Submodule k V}
    (hSplitU : IsOrthogonalSplitting Δ (Fin.cons U₀ W_U)) (hU0 : restrictSubmodule Δ U₀ = 0)
    (hindU : ∀ i, IsIndecomposable (restrictSubmodule Δ (W_U i)))
    (hneU : ∀ i, restrictSubmodule Δ (W_U i) ≠ 0)
    (hSplitV : IsOrthogonalSplitting Θ (Fin.cons V₀ W_V)) (hV0 : restrictSubmodule Θ V₀ = 0)
    (hindV : ∀ j, IsIndecomposable (restrictSubmodule Θ (W_V j)))
    (hneV : ∀ j, restrictSubmodule Θ (W_V j) ≠ 0) (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    r = s ∧ Nonempty (U₀ ≃ₗ[k] V₀) ∧
      IsIsomorphicWith ψ (restrictSubmodule Δ U₀) (restrictSubmodule Θ V₀) ∧
      ∃ τ : Fin r ≃ Fin s, ∀ i, IsSymmetricallyEquivalentWith ψ
        (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V (τ i))) := by
  obtain ⟨_, _, he₀, hiso0, τ, hτ⟩ :=
    exists_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable hd
      (isOrthogonalSplitting_option_of_fin_cons hSplitU) hU0 hindU hneU
      (isOrthogonalSplitting_option_of_fin_cons hSplitV) hV0 hindV hneV h
  exact ⟨Fin.equiv_iff_eq.mp ⟨τ⟩, he₀, hiso0, τ, hτ⟩

/-- `Fin r` / `Fin s` specialization of
`exists_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable` via `Fin.cons`,
establishing `r = s`, radical isomorphism, and summandwise symmetric equivalence. -/
theorem exists_fin_equiv_symmetricallyEquivalent_of_zero_and_nonzero_indecomposable
    {r s : ℕ} (hd : 3 ≤ d) {U₀ : Submodule k U} {W_U : Fin r → Submodule k U}
    {V₀ : Submodule k V} {W_V : Fin s → Submodule k V}
    (hSplitU : IsOrthogonalSplitting Δ (Fin.cons U₀ W_U)) (hU0 : restrictSubmodule Δ U₀ = 0)
    (hindU : ∀ i, IsIndecomposable (restrictSubmodule Δ (W_U i)))
    (hneU : ∀ i, restrictSubmodule Δ (W_U i) ≠ 0)
    (hSplitV : IsOrthogonalSplitting Θ (Fin.cons V₀ W_V)) (hV0 : restrictSubmodule Θ V₀ = 0)
    (hindV : ∀ j, IsIndecomposable (restrictSubmodule Θ (W_V j)))
    (hneV : ∀ j, restrictSubmodule Θ (W_V j) ≠ 0) (h : IsSymmetricallyEquivalent Δ Θ) :
    r = s ∧ Nonempty (U₀ ≃ₗ[k] V₀) ∧
      IsIsomorphic (restrictSubmodule Δ U₀) (restrictSubmodule Θ V₀) ∧
      ∃ τ : Fin r ≃ Fin s, ∀ i, IsSymmetricallyEquivalent
        (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V (τ i))) := by
  obtain ⟨ψ, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h
  obtain ⟨hrs, he₀, hiso0, τ, hτ⟩ :=
    exists_fin_equiv_symmetricallyEquivalentWith_of_zero_and_nonzero_indecomposable
      hd hSplitU hU0 hindU hneU hSplitV hV0 hindV hneV hψ
  exact ⟨hrs, he₀, hiso0.isIsomorphic, τ, fun i ↦ (hτ i).isSymmetricallyEquivalent⟩
end ZeroAndIndecomposableField

section CanonicalDecompositionField

variable {k U V S T : Type*} {d : ℕ} [Field k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

private noncomputable def piEquivOfIsOrthogonalSplitting {M P ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {W : ι → Submodule k M} (hW : IsOrthogonalSplitting Ξ W) :
    (∀ i : ι, W i) ≃ₗ[k] M :=
  let p (i : ι) : M →ₗ[k] W i :=
    (W i).projectionOnto (⨆ (j : ι) (_ : j ≠ i), W j) (hW.isBinaryDirectSum_iSup_ne i).1
  let f : (∀ i : ι, W i) →ₗ[k] M := ∑ i : ι, (W i).subtype ∘ₗ LinearMap.proj i
  let g : M →ₗ[k] (∀ i : ι, W i) := LinearMap.pi p
  { toLinearMap := f
    invFun := g
    left_inv w := funext fun j ↦ by
      have hfg : g (f.toFun w) j = p j (∑ i : ι, (w i : M)) := by simp [f, g]
      rw [hfg, _root_.map_sum, Finset.sum_eq_single j (fun i _ hij ↦
          Submodule.projectionOnto_apply_of_mem_right _
            (le_iSup₂_of_le (a := W i) i hij le_rfl (w i).2)) (by simp),
        Submodule.projectionOnto_apply_left _ (w j)]
    right_inv x := by
      have hgf : f.toFun (g x) = (∑ i : ι, hW.projection i) x := by
        simp [f, g, LinearMap.sum_apply]; rfl
      have hker : ⊤ ≤ LinearMap.ker ((∑ i : ι, hW.projection i) - LinearMap.id) := by
        rw [← hW.iSup_eq_top]; refine iSup_le fun j y hy ↦ ?_
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.id_apply,
          Finset.sum_eq_single j (fun i _ hij ↦ hW.projection_apply_of_mem_ne hij.symm hy)
            (by simp), hW.projection_apply_of_mem hy, sub_self]
      have hx0 := LinearMap.mem_ker.mp (hker Submodule.mem_top : x ∈ _)
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx0
      exact hgf.trans hx0 }

private theorem compLinearMap_piEquivOfIsOrthogonalSplitting {M P ι : Type*} [Fintype ι]
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {W : ι → Submodule k M}
    (hd : 1 ≤ d) (hW : IsOrthogonalSplitting Ξ W) :
    Ξ.compLinearMap (fun _ ↦ (piEquivOfIsOrthogonalSplitting hW).toLinearMap) =
      piDirectSum (fun i ↦ W i) (fun i ↦ restrictSubmodule Ξ (W i)) := by
  ext v
  have hv_eq : (fun r ↦ piEquivOfIsOrthogonalSplitting hW (v r)) =
      ∑ i : ι, fun r ↦ (v r i : M) := by ext r; simp [piEquivOfIsOrthogonalSplitting]
  rw [compLinearMap_apply, LinearEquiv.coe_coe, hv_eq, hW.map_sum hd fun i r ↦ (v r i).2,
    piDirectSum_apply]; rfl

private def submoduleMapSubtypeEquiv {M : Type*} [AddCommGroup M] [Module k M]
    (M' : Submodule k M) (P : Submodule k M') : P ≃ₗ[k] P.map M'.subtype :=
  { toFun := fun x ↦ ⟨(x : M), ⟨x, x.2, rfl⟩⟩
    invFun := fun y ↦ ⟨⟨(y : M), by obtain ⟨z, _, hzy⟩ := y.2; exact hzy ▸ z.2⟩, by
      obtain ⟨z, hz, hzy⟩ := y.2; rwa [show (⟨(y : M), _⟩ : M') = z from Subtype.ext hzy.symm]⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def canonicalProdPiEquiv {M P : Type*} {r : ℕ}
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {M' : Submodule k M} (hCompl : IsCompl (jointRadical Ξ) M')
    {W' : Fin r → Submodule k M'} (hW' : IsOrthogonalSplitting (restrictSubmodule Ξ M') W') :
    (jointRadical Ξ × (∀ i : Fin r, (W' i).map M'.subtype)) ≃ₗ[k] M :=
  ((LinearEquiv.refl k (jointRadical Ξ)).prodCongr
    ((LinearEquiv.piCongrRight fun i ↦ (submoduleMapSubtypeEquiv M' (W' i)).symm).trans
      (piEquivOfIsOrthogonalSplitting hW'))).trans
    ((jointRadical Ξ).prodEquivOfIsCompl M' hCompl)

private theorem compLinearMap_canonicalProdPiEquiv {M P : Type*} {r : ℕ}
    [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
    {Ξ : (Fin d → M) →ₘₗ[k] P} {M' : Submodule k M} (hd : 1 ≤ d)
    (hCompl : IsCompl (jointRadical Ξ) M') (hBin : IsBinaryDirectSum Ξ (jointRadical Ξ) M')
    (hRad0 : restrictSubmodule Ξ (jointRadical Ξ) = 0)
    {W' : Fin r → Submodule k M'} (hW' : IsOrthogonalSplitting (restrictSubmodule Ξ M') W') :
    Ξ.compLinearMap (fun _ ↦ (canonicalProdPiEquiv hCompl hW').toLinearMap) =
      outerDirectSum (0 : (Fin d → jointRadical Ξ) →ₘₗ[k] P)
        (piDirectSum (fun i ↦ (W' i).map M'.subtype)
          (fun i ↦ restrictSubmodule Ξ ((W' i).map M'.subtype))) := by
  ext v
  let ePi := (LinearEquiv.piCongrRight fun i ↦ (submoduleMapSubtypeEquiv M' (W' i)).symm).trans
    (piEquivOfIsOrthogonalSplitting hW')
  have hprod := congrFun (congrArg DFunLike.coe (hBin.compLinearMap_prodEquivOfIsCompl hd))
    (fun t ↦ (LinearEquiv.refl k (jointRadical Ξ)).prodCongr ePi (v t))
  have hpi := congrFun (congrArg DFunLike.coe
    (compLinearMap_piEquivOfIsOrthogonalSplitting hd hW'))
    (fun t i ↦ (submoduleMapSubtypeEquiv M' (W' i)).symm ((v t).2 i))
  simp only [canonicalProdPiEquiv, compLinearMap_apply, LinearEquiv.coe_coe, outerDirectSum_apply,
    Function.comp_def, hRad0, zero_apply, zero_add] at hprod hpi ⊢
  exact hprod.trans (hpi.trans (by simp only [piDirectSum_apply]; rfl))

/-- **Canonical outer-direct-sum decomposition under symmetric equivalence**: over a field `k` on
finite-dimensional `U, V` (`3 ≤ d`), symmetrically equivalent maps with respect to `ψ` decompose as
outer direct sums of `0` on their isomorphic joint radicals and `Π`-direct sums of pairwise
symmetrically equivalent jointly nondegenerate indecomposable summands. -/
theorem exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith
    (hd : 3 ≤ d) {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    ∃ (r : ℕ) (W_U : Fin r → Submodule k U) (W_V : Fin r → Submodule k V)
      (_ : jointRadical Δ ≃ₗ[k] jointRadical Θ)
      (eU : (jointRadical Δ × (∀ i : Fin r, W_U i)) ≃ₗ[k] U)
      (eV : (jointRadical Θ × (∀ i : Fin r, W_V i)) ≃ₗ[k] V),
      Δ.compLinearMap (fun _ ↦ eU.toLinearMap) =
        outerDirectSum (0 : (Fin d → jointRadical Δ) →ₘₗ[k] S)
          (piDirectSum (fun i ↦ W_U i) (fun i ↦ restrictSubmodule Δ (W_U i))) ∧
      Θ.compLinearMap (fun _ ↦ eV.toLinearMap) =
        outerDirectSum (0 : (Fin d → jointRadical Θ) →ₘₗ[k] T)
          (piDirectSum (fun i ↦ W_V i) (fun i ↦ restrictSubmodule Θ (W_V i))) ∧
      (∀ i : Fin r, IsIndecomposable (restrictSubmodule Δ (W_U i)) ∧
        IsJointNondegenerate (restrictSubmodule Δ (W_U i))) ∧
      (∀ i : Fin r, IsIndecomposable (restrictSubmodule Θ (W_V i)) ∧
        IsJointNondegenerate (restrictSubmodule Θ (W_V i))) ∧
      ∀ i : Fin r, IsSymmetricallyEquivalentWith ψ
        (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V i)) := by
  obtain ⟨U', hComplU, hBinU, hRadU0, hndU', _, _⟩ :=
    exists_isCompl_jointRadical_splitting (by omega) Δ
  obtain ⟨V', hComplV, hBinV, hRadV0, hndV', _, _⟩ :=
    exists_isCompl_jointRadical_splitting (by omega) Θ
  obtain ⟨r, W_U', hDecompU', hindU'⟩ := exists_isDirectSumDecomposition_isIndecomposable hd hndU'
  obtain ⟨_, W_V'', hDecompV'', hindV''⟩ :=
    exists_isDirectSumDecomposition_isIndecomposable hd hndV'
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨τ, hτ⟩ := exists_equiv_isSymmetricallyEquivalentWith_of_isIndecomposable
    hd hndU' hndV' hDecompU' hDecompV'' hindU' hindV''
    (IsSymmetricallyEquivalentWith.restrictSubmodule_of_isCompl_jointRadical
      hComplU hComplV ⟨φ, hφ⟩)
  let W_V' : Fin r → Submodule k V' := W_V'' ∘ τ
  have hDecompV' : IsDirectSumDecomposition (restrictSubmodule Θ V') W_V' :=
    (isDirectSumDecomposition_comp_equiv τ W_V'').mpr hDecompV''
  let W_U : Fin r → Submodule k U := fun i ↦ (W_U' i).map U'.subtype
  let W_V : Fin r → Submodule k V := fun i ↦ (W_V' i).map V'.subtype
  let eqU (i : Fin r) : W_U' i ≃ₗ[k] W_U i := submoduleMapSubtypeEquiv U' (W_U' i)
  let eqV (i : Fin r) : W_V' i ≃ₗ[k] W_V i := submoduleMapSubtypeEquiv V' (W_V' i)
  have hrestU (i : Fin r) :
      (restrictSubmodule Δ (W_U i)).compLinearMap (fun _ ↦ (eqU i).toLinearMap) =
        restrictSubmodule (restrictSubmodule Δ U') (W_U' i) := by ext; rfl
  have hrestV (i : Fin r) :
      (restrictSubmodule Θ (W_V i)).compLinearMap (fun _ ↦ (eqV i).toLinearMap) =
        restrictSubmodule (restrictSubmodule Θ V') (W_V' i) := by ext; rfl
  refine ⟨r, W_U, W_V, jointRadicalEquivOfSymmetricallyEquivalent hφ ⟨0, by omega⟩,
    canonicalProdPiEquiv hComplU hDecompU'.1, canonicalProdPiEquiv hComplV hDecompV'.1,
    compLinearMap_canonicalProdPiEquiv (by omega) hComplU hBinU hRadU0 hDecompU'.1,
    compLinearMap_canonicalProdPiEquiv (by omega) hComplV hBinV hRadV0 hDecompV'.1,
    fun i ↦ ⟨(isIndecomposable_compLinearMap_equiv (eqU i) _).mp ((hrestU i).symm ▸ hindU' i),
      (isJointNondegenerate_compLinearMap_equiv (eqU i) _).mp
        ((hrestU i).symm ▸ hDecompU'.1.isJointNondegenerate_restrictSubmodule hndU' i)⟩,
    fun i ↦ ⟨(isIndecomposable_compLinearMap_equiv (eqV i) _).mp ((hrestV i).symm ▸ hindV'' (τ i)),
      (isJointNondegenerate_compLinearMap_equiv (eqV i) _).mp
        ((hrestV i).symm ▸ hDecompV'.1.isJointNondegenerate_restrictSubmodule hndV' i)⟩,
    fun i ↦ ?_⟩
  have h1 : IsIsomorphicWith (LinearEquiv.refl k S) (restrictSubmodule Δ (W_U i))
      (restrictSubmodule (restrictSubmodule Δ U') (W_U' i)) := ⟨(eqU i).symm, fun _ ↦ rfl⟩
  have h2 : IsIsomorphicWith (LinearEquiv.refl k T)
      (restrictSubmodule (restrictSubmodule Θ V') (W_V' i)) (restrictSubmodule Θ (W_V i)) :=
    ⟨eqV i, fun _ ↦ rfl⟩
  exact h1.isSymmetricallyEquivalentWith.trans ((hτ i).trans h2.isSymmetricallyEquivalentWith)

/-- Variable-target counterpart of
`exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith`. -/
theorem exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalent
    (hd : 3 ≤ d) {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalent Δ Θ) :
    ∃ (r : ℕ) (W_U : Fin r → Submodule k U) (W_V : Fin r → Submodule k V)
      (_ : jointRadical Δ ≃ₗ[k] jointRadical Θ)
      (eU : (jointRadical Δ × (∀ i : Fin r, W_U i)) ≃ₗ[k] U)
      (eV : (jointRadical Θ × (∀ i : Fin r, W_V i)) ≃ₗ[k] V),
      Δ.compLinearMap (fun _ ↦ eU.toLinearMap) =
        outerDirectSum (0 : (Fin d → jointRadical Δ) →ₘₗ[k] S)
          (piDirectSum (fun i ↦ W_U i) (fun i ↦ restrictSubmodule Δ (W_U i))) ∧
      Θ.compLinearMap (fun _ ↦ eV.toLinearMap) =
        outerDirectSum (0 : (Fin d → jointRadical Θ) →ₘₗ[k] T)
          (piDirectSum (fun i ↦ W_V i) (fun i ↦ restrictSubmodule Θ (W_V i))) ∧
      (∀ i : Fin r, IsIndecomposable (restrictSubmodule Δ (W_U i)) ∧
        IsJointNondegenerate (restrictSubmodule Δ (W_U i))) ∧
      (∀ i : Fin r, IsIndecomposable (restrictSubmodule Θ (W_V i)) ∧
        IsJointNondegenerate (restrictSubmodule Θ (W_V i))) ∧
      ∀ i : Fin r, IsSymmetricallyEquivalent
        (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V i)) := by
  obtain ⟨ψ, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h
  obtain ⟨r, W_U, W_V, e₀, eU, eV, hΔ, hΘ, hindU, hindV, hsym⟩ :=
    exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith hd hψ
  exact ⟨r, W_U, W_V, e₀, eU, eV, hΔ, hΘ, hindU, hindV, fun i ↦ (hsym i).isSymmetricallyEquivalent⟩
end CanonicalDecompositionField

/-! ### 5. Counterexample when zero `1`-dimensional indecomposable summands are allowed -/

section Erratum2

/-- Every `d`-linear map on a `1`-dimensional vector space over a field is indecomposable. -/
theorem isIndecomposable_of_finrank_eq_one {k V T : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    (Θ : (Fin d → V) →ₘₗ[k] T) (h1 : Module.finrank k V = 1) :
    IsIndecomposable Θ := by
  have _ : Module.Finite k V := Module.finite_of_finrank_eq_succ h1
  refine ⟨Module.nontrivial_of_finrank_eq_succ h1, ?_⟩
  rintro ⟨P, Q, hP, hQ, hPQ⟩
  have hPpos : 0 < Module.finrank k P := Module.finrank_pos_iff.mpr hP
  have hQpos : 0 < Module.finrank k Q := Module.finrank_pos_iff.mpr hQ
  have hsum : Module.finrank k P + Module.finrank k Q = 1 := by
    rw [← Module.finrank_prod, (P.prodEquivOfIsCompl Q hPQ.1).finrank_eq, h1]
  omega

/-- Disproof of the un-repaired summand-count equality when zero `1`-dimensional indecomposable
summands are not excluded: on `Fin 3 → ℂ` with `d = 3`, `0` is symmetrically equivalent to itself
yet decomposes into `U₀ ⊕ W_U 0` (`r = 1`) and `V₀ ⊕ W_V 0 ⊕ W_V 1` (`s = 2`) with all summands
indecomposable while `1 ≠ 2` and `IsEmpty (Fin 1 ≃ Fin 2)`. -/
theorem not_card_eq_of_zero_indecomposable_summands :
    let Δ : (Fin 3 → (Fin 3 → ℂ)) →ₘₗ[ℂ] ℂ := 0
    let Θ : (Fin 3 → (Fin 3 → ℂ)) →ₘₗ[ℂ] ℂ := 0
    ∃ (U₀ : Submodule ℂ (Fin 3 → ℂ)) (W_U : Fin 1 → Submodule ℂ (Fin 3 → ℂ))
      (V₀ : Submodule ℂ (Fin 3 → ℂ)) (W_V : Fin 2 → Submodule ℂ (Fin 3 → ℂ)),
      IsSymmetricallyEquivalent Δ Θ ∧
      IsDirectSumDecomposition Δ (Fin.cons U₀ W_U) ∧ restrictSubmodule Δ U₀ = 0 ∧
      (∀ i : Fin 1, IsIndecomposable (restrictSubmodule Δ (W_U i))) ∧
      IsDirectSumDecomposition Θ (Fin.cons V₀ W_V) ∧ restrictSubmodule Θ V₀ = 0 ∧
      (∀ j : Fin 2, IsIndecomposable (restrictSubmodule Θ (W_V j))) ∧
      (1 : ℕ) ≠ 2 ∧ IsEmpty (Fin 1 ≃ Fin 2) := by
  intro Δ Θ
  let e (m : Fin 3) : Fin 3 → ℂ := Pi.single m 1
  let L (m : Fin 3) : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ {e m}
  have he_ne (m : Fin 3) : e m ≠ 0 :=
    fun h ↦ (one_ne_zero (α := ℂ)) (by simpa [e] using congrFun h m)
  have hL_finrank (m : Fin 3) : Module.finrank ℂ (L m) = 1 := finrank_span_singleton (he_ne m)
  have hL_nt (m : Fin 3) : Nontrivial (L m) :=
    Submodule.nontrivial_iff_ne_bot.mpr (Submodule.span_singleton_eq_bot.not.mpr (he_ne m))
  have hL_coord {m n : Fin 3} (hmn : m ≠ n) {y : Fin 3 → ℂ} (hy : y ∈ L m) : y n = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; simp [e, Pi.single_eq_of_ne hmn.symm]
  have hL_top : (L 0 ⊔ L 1) ⊔ L 2 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [show x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 by ext m; fin_cases m <;> simp [e]]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  let U₀ : Submodule ℂ (Fin 3 → ℂ) := L 0 ⊔ L 1
  let W_U : Fin 1 → Submodule ℂ (Fin 3 → ℂ) := fun _ ↦ L 2
  let V₀ : Submodule ℂ (Fin 3 → ℂ) := L 0
  let W_V : Fin 2 → Submodule ℂ (Fin 3 → ℂ) := ![L 1, L 2]
  have hconsU : Fin.cons U₀ W_U = ![U₀, L 2] := by ext i x; fin_cases i <;> rfl
  have hconsV : Fin.cons V₀ W_V = L := by ext m x; fin_cases m <;> rfl
  have hDisjU : Disjoint U₀ (L 2) := Submodule.disjoint_def.mpr fun y hy01 hy2 ↦ by
    have hy2_zero : y 2 = 0 := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy01
      simp [hL_coord (by decide : (0 : Fin 3) ≠ 2) ha, hL_coord (by decide : (1 : Fin 3) ≠ 2) hb]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy2
    simp [show c = 0 by simpa [e] using hy2_zero]
  have hSplitU : IsOrthogonalSplitting Δ (Fin.cons U₀ W_U) := by
    rw [hconsU, isOrthogonalSplitting_fin_two_iff]
    exact ⟨IsCompl.of_eq hDisjU.eq_bot hL_top, fun _ _ ↦ rfl⟩
  have hindepL : iSupIndep L := fun m ↦ Submodule.disjoint_def.mpr fun y hym hy_other ↦ by
    have hym_zero : y m = 0 := (iSup₂_le fun n hnm z hz ↦ hL_coord hnm hz :
      (⨆ (n : Fin 3) (_ : n ≠ m), L n) ≤ LinearMap.ker (LinearMap.proj m : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))
      hy_other
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hym
    simp [show c = 0 by simpa [e] using hym_zero]
  have hiSupL : ⨆ m, L m = ⊤ :=
    eq_top_iff.mpr (hL_top ▸ sup_le (sup_le (le_iSup L 0) (le_iSup L 1)) (le_iSup L 2))
  have hSplitV : IsOrthogonalSplitting Θ (Fin.cons V₀ W_V) := by
    rw [hconsV]; exact ⟨⟨hindepL, hiSupL⟩, fun _ _ ↦ rfl⟩
  have hU0_nt : Nontrivial U₀ := Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦
    he_ne 0 ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_sup_left (Submodule.subset_span rfl)))
  refine ⟨U₀, W_U, V₀, W_V, IsSymmetricallyEquivalent.refl 0,
    ⟨hSplitU, fun i ↦ by fin_cases i <;> [exact hU0_nt; exact hL_nt 2]⟩,
    zero_restrictSubmodule U₀, fun _ ↦ isIndecomposable_of_finrank_eq_one _ (hL_finrank 2),
    ⟨hSplitV, fun m ↦ by rw [hconsV]; exact hL_nt m⟩, zero_restrictSubmodule V₀,
    fun j ↦ by fin_cases j <;> exact isIndecomposable_of_finrank_eq_one _ (hL_finrank _),
    by omega, ⟨fun f ↦ by have := Fintype.card_congr f; norm_num at this⟩⟩

end Erratum2

end Papers.arxiv_2110_07915
