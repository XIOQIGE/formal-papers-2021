module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luther Rinehart, "Eigenstates of C*-Algebras", arXiv:2102.07049,
https://arxiv.org/abs/2102.07049. Original paper copyright (c) 2021 Luther Rinehart, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Eigenstates of Unital Complex $C^*$-Algebras: Core Theory

This module formalizes the basic definitions and properties of eigenstates and eigenvalues in
a unital complex $C^*$-algebra `A`:

* **Eigenstates and eigenvalues**: `Papers.arxiv_2102_07049.IsEigenstate` and
  `Papers.arxiv_2102_07049.IsEigenvalue`.
* **Spectral inclusion**: every eigenvalue of `x` belongs to `spectrum ℂ x`.
* **Variational characterization**: a state `E` is an eigenstate of `x` with eigenvalue `μ` if
  and only if `E (star (x - algebraMap ℂ A μ) * (x - algebraMap ℂ A μ)) = 0`.
* **Vector states**: for a unital $*$-representation `π` on a Hilbert space `H` and a unit
  vector `v`, the vector state `Papers.arxiv_2102_07049.vectorState π v` is an eigenstate of `x`
  with eigenvalue `μ` if and only if `π x v = μ • v`.
* **Linear independence**: any family or set of eigenstates of `x` with distinct eigenvalues is
  linearly independent.

## Main declarations

* `Papers.arxiv_2102_07049.IsEigenstate`, `Papers.arxiv_2102_07049.IsEigenvalue`
* `Papers.arxiv_2102_07049.IsEigenstate.mem_spectrum`,
  `Papers.arxiv_2102_07049.IsEigenvalue.mem_spectrum`
* `Papers.arxiv_2102_07049.isEigenstate_iff_map_star_mul_self_eq_zero`
* `Papers.arxiv_2102_07049.vectorState`,
  `Papers.arxiv_2102_07049.vectorState_mem_stateSpace`,
  `Papers.arxiv_2102_07049.isEigenstate_vectorState_iff`
* `Papers.arxiv_2102_07049.linearIndependent_of_isEigenstate`,
  `Papers.arxiv_2102_07049.linearIndependent_set_of_isEigenstate`

## Source correspondence

All references are to `main.tex` (`arXiv:2102.07049`):
* Definition 1 (lines 24–26): `Papers.arxiv_2102_07049.IsEigenstate`,
  `Papers.arxiv_2102_07049.IsEigenvalue`.
* Theorem 1 (lines 27–32): `Papers.arxiv_2102_07049.IsEigenstate.mem_spectrum`,
  `Papers.arxiv_2102_07049.IsEigenvalue.mem_spectrum`.
* Theorem 2 (``, lines 33–41):
  `Papers.arxiv_2102_07049.isEigenstate_iff_map_star_mul_self_eq_zero`.
* Theorem 3 (lines 43–50): `Papers.arxiv_2102_07049.vectorState`,
  `Papers.arxiv_2102_07049.vectorState_mem_stateSpace`,
  `Papers.arxiv_2102_07049.isEigenstate_vectorState_iff`.
* Theorem 6 (lines 70–82): `Papers.arxiv_2102_07049.linearIndependent_of_isEigenstate`,
  `Papers.arxiv_2102_07049.linearIndependent_set_of_isEigenstate`.

## Formalization Notes

None in the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2102_07049

open scoped ComplexOrder CStarAlgebra InnerProductSpace

section EigenstateDefs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- A state `E ∈ TauCeti.stateSpace A` on a unital complex $C^*$-algebra `A` is an
**eigenstate** of `x : A` with **eigenvalue** `μ : ℂ` if `E (y * x) = μ * E y` for every
`y : A`. -/
def IsEigenstate (E : WeakDual ℂ A) (x : A) (μ : ℂ) : Prop :=
  E ∈ TauCeti.stateSpace A ∧ ∀ y : A, E (y * x) = μ * E y

/-- Definitional unfolding of `Papers.arxiv_2102_07049.IsEigenstate`. -/
theorem isEigenstate_def {E : WeakDual ℂ A} {x : A} {μ : ℂ} :
    IsEigenstate E x μ ↔ E ∈ TauCeti.stateSpace A ∧ ∀ y : A, E (y * x) = μ * E y :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2102_07049.IsEigenstate`. -/
@[simp, grind =]
theorem isEigenstate_iff {E : WeakDual ℂ A} {x : A} {μ : ℂ} :
    IsEigenstate E x μ ↔ E ∈ TauCeti.stateSpace A ∧ ∀ y : A, E (y * x) = μ * E y :=
  Iff.rfl

/-- An eigenstate belongs to `TauCeti.stateSpace A`. -/
theorem IsEigenstate.mem_stateSpace {E : WeakDual ℂ A} {x : A} {μ : ℂ}
    (hE : IsEigenstate E x μ) : E ∈ TauCeti.stateSpace A :=
  hE.1

/-- Left-multiplication eigenstate equation `E (y * x) = μ * E y`. -/
theorem IsEigenstate.apply_mul {E : WeakDual ℂ A} {x : A} {μ : ℂ}
    (hE : IsEigenstate E x μ) (y : A) : E (y * x) = μ * E y :=
  hE.2 y

/-- A scalar `μ : ℂ` is an **eigenvalue** of `x : A` if there exists a state `E` of `A` that
is an eigenstate of `x` with eigenvalue `μ`. -/
def IsEigenvalue (x : A) (μ : ℂ) : Prop :=
  ∃ E : WeakDual ℂ A, IsEigenstate E x μ

/-- Definitional unfolding of `Papers.arxiv_2102_07049.IsEigenvalue`. -/
theorem isEigenvalue_def {x : A} {μ : ℂ} :
    IsEigenvalue x μ ↔ ∃ E : WeakDual ℂ A, IsEigenstate E x μ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2102_07049.IsEigenvalue`. -/
@[simp, grind =]
theorem isEigenvalue_iff {x : A} {μ : ℂ} :
    IsEigenvalue x μ ↔ ∃ E : WeakDual ℂ A, IsEigenstate E x μ :=
  Iff.rfl

end EigenstateDefs

section EigenstateProps

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Evaluating an eigenstate `E` of `x` with eigenvalue `μ` at `x` yields `μ`. -/
theorem IsEigenstate.apply_self {E : WeakDual ℂ A} {x : A} {μ : ℂ}
    (hE : IsEigenstate E x μ) : E x = μ := by
  have h1 := hE.apply_mul 1
  rw [one_mul, TauCeti.map_one_of_mem_stateSpace hE.mem_stateSpace, mul_one] at h1
  exact h1

/-- An eigenstate of `x` has a unique eigenvalue. -/
theorem IsEigenstate.eigenvalue_eq {E : WeakDual ℂ A} {x : A} {μ₁ μ₂ : ℂ}
    (h₁ : IsEigenstate E x μ₁) (h₂ : IsEigenstate E x μ₂) : μ₁ = μ₂ :=
  h₁.apply_self.symm.trans h₂.apply_self

/-- If `E` is an eigenstate of `x` with eigenvalue `μ`, then `μ` lies in `spectrum ℂ x`. -/
theorem IsEigenstate.mem_spectrum {E : WeakDual ℂ A} {x : A} {μ : ℂ}
    (hE : IsEigenstate E x μ) : μ ∈ spectrum ℂ x := by
  rw [spectrum.mem_iff]
  intro hunit
  let u := hunit.unit
  let y : A := -((u⁻¹ : Aˣ) : A)
  have hu : (u : A) = algebraMap ℂ A μ - x := hunit.unit_spec
  have hy : y * (x - algebraMap ℂ A μ) = 1 := by
    calc
      y * (x - algebraMap ℂ A μ) = -((u⁻¹ : Aˣ) : A) * -((u : Aˣ) : A) := by
        rw [hu, neg_sub]
      _ = ((u⁻¹ : Aˣ) : A) * (u : A) := neg_mul_neg _ _
      _ = (((u⁻¹ * u : Aˣ) : A)) := (Units.val_mul u⁻¹ u).symm
      _ = 1 := by rw [inv_mul_cancel, Units.val_one]
  have hzero : E (y * (x - algebraMap ℂ A μ)) = 0 := by
    rw [mul_sub, map_sub, hE.apply_mul y, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      map_smul, smul_eq_mul, sub_self]
  rw [hy, TauCeti.map_one_of_mem_stateSpace hE.mem_stateSpace] at hzero
  exact one_ne_zero hzero

/-- Every eigenvalue of `x` is contained in `spectrum ℂ x`. -/
theorem IsEigenvalue.mem_spectrum {x : A} {μ : ℂ} (hμ : IsEigenvalue x μ) :
    μ ∈ spectrum ℂ x := by
  obtain ⟨E, hE⟩ := hμ
  exact hE.mem_spectrum

/-- Variational characterization of eigenstates: a state `E ∈ TauCeti.stateSpace A` is an
eigenstate of `x` with eigenvalue `μ` if and only if
`E (star (x - algebraMap ℂ A μ) * (x - algebraMap ℂ A μ)) = 0`. -/
theorem isEigenstate_iff_map_star_mul_self_eq_zero {E : WeakDual ℂ A}
    (hE : E ∈ TauCeti.stateSpace A) (x : A) (μ : ℂ) :
    IsEigenstate E x μ ↔ E (star (x - algebraMap ℂ A μ) * (x - algebraMap ℂ A μ)) = 0 := by
  constructor
  · intro h
    have hmul : E (star (x - algebraMap ℂ A μ) * (x - algebraMap ℂ A μ)) =
        E (star (x - algebraMap ℂ A μ) * x) -
          μ * E (star (x - algebraMap ℂ A μ)) := by
      rw [mul_sub, map_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        map_smul, smul_eq_mul]
    rw [hmul, h.apply_mul, sub_self]
  · intro hz
    refine ⟨hE, fun y ↦ ?_⟩
    let ω : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (WeakDual.toStrongDual E).toLinearMap
      fun _ ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hE ha
    have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω (star y) (x - algebraMap ℂ A μ)
    have hω_eval : ∀ z : A, ω z = E z := fun _ ↦ rfl
    rw [star_star, hω_eval, hω_eval, hω_eval, hz, norm_zero, mul_zero] at hcs
    have hnorm0 : ‖E (y * (x - algebraMap ℂ A μ))‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    have heq0 : E (y * (x - algebraMap ℂ A μ)) = 0 := norm_eq_zero.mp hnorm0
    rw [mul_sub, map_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      map_smul, smul_eq_mul, sub_eq_zero] at heq0
    exact heq0

end EigenstateProps

section VectorStates

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuous linear functional `x ↦ ⟪v, π x v⟫_ℂ` on `A` associated with a unital
$*$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` and a vector `v : H`, viewed in `WeakDual ℂ A`.
When `‖v‖ = 1`, this is the **vector state** associated with `v`. -/
noncomputable def vectorState (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) : WeakDual ℂ A :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟪v, π x v⟫_ℂ
        map_add' := fun x y ↦ by
          simp only [map_add, FunLike.coe_add, Pi.add_apply, inner_add_right]
        map_smul' := fun c x ↦ by
          simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
            RingHom.id_apply, smul_eq_mul] }
      (‖v‖ ^ 2) fun x ↦ by
        have h1 : ‖⟪v, π x v⟫_ℂ‖ ≤ ‖v‖ * ‖π x v‖ := norm_inner_le_norm v (π x v)
        have h2 : ‖π x v‖ ≤ ‖π x‖ * ‖v‖ := (π x).le_opNorm v
        have h3 : ‖π x‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le π x
        calc
          ‖⟪v, π x v⟫_ℂ‖ ≤ ‖v‖ * ‖π x v‖ := h1
          _ ≤ ‖v‖ * (‖π x‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
          _ ≤ ‖v‖ * (‖x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
              (norm_nonneg v)
          _ = ‖v‖ ^ 2 * ‖x‖ := by ring

/-- Definitional equation for `Papers.arxiv_2102_07049.vectorState`. -/
theorem vectorState_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (x : A) :
    vectorState π v x = ⟪v, π x v⟫_ℂ := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2102_07049.vectorState`. -/
@[simp, grind =]
theorem vectorState_apply (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) (x : A) :
    vectorState π v x = ⟪v, π x v⟫_ℂ := by
  rfl

/-- For any unit vector `v : H` (`‖v‖ = 1`), `vectorState π v` is a state of `A`. -/
theorem vectorState_mem_stateSpace [PartialOrder A] [StarOrderedRing A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {v : H} (hv : ‖v‖ = 1) :
    vectorState π v ∈ TauCeti.stateSpace A := by
  refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    rw [vectorState_apply, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact Complex.nonneg_iff.mpr
      ⟨inner_self_nonneg (𝕜 := ℂ) (x := π b v), (inner_self_im (𝕜 := ℂ) (π b v)).symm⟩
  · rw [vectorState_apply, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    simp [hv]

/-- Coincidence of eigenstates and eigenvectors for vector states: for a unital
$*$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` and a unit vector `v : H`, `vectorState π v` is
an eigenstate of `x` with eigenvalue `μ` if and only if `π x v = μ • v`. -/
theorem isEigenstate_vectorState_iff [PartialOrder A] [StarOrderedRing A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {v : H} (hv : ‖v‖ = 1) (x : A) (μ : ℂ) :
    IsEigenstate (vectorState π v) x μ ↔ π x v = μ • v := by
  have hstate : vectorState π v ∈ TauCeti.stateSpace A := vectorState_mem_stateSpace π hv
  constructor
  · intro heig
    have hvar := (isEigenstate_iff_map_star_mul_self_eq_zero hstate x μ).mp heig
    rw [vectorState_apply, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K] at hvar
    have hnorm0 : ‖π (x - algebraMap ℂ A μ) v‖ = 0 := by
      have hre : ‖π (x - algebraMap ℂ A μ) v‖ ^ 2 = 0 := by
        simpa [Complex.coe_algebraMap] using hvar
      exact sq_eq_zero_iff.mp hre
    have hsub0 : π (x - algebraMap ℂ A μ) v = 0 := norm_eq_zero.mp hnorm0
    rw [map_sub, sub_apply, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      smul_apply, one_apply_eq_self, sub_eq_zero] at hsub0
    exact hsub0
  · intro hv_eig
    refine ⟨hstate, fun y ↦ ?_⟩
    rw [vectorState_apply, vectorState_apply, map_mul, mul_apply_eq_comp, hv_eig,
      map_smul, inner_smul_right]

end VectorStates

section LinearIndependence

private lemma weakDual_sum_apply {A : Type*} [CStarAlgebra A] {ι : Type*}
    (u : Finset ι) (f : ι → WeakDual ℂ A) (z : A) :
    (∑ j ∈ u, f j) z = ∑ j ∈ u, f j z := by
  classical
  induction u using Finset.induction_on with
  | empty => rfl
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) z + (∑ j ∈ u, f j) z = _
    rw [ih]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma linearIndependent_finset_card {ι : Type*} {x : A}
    {E : ι → WeakDual ℂ A} {μ : ι → ℂ}
    (hE : ∀ i, IsEigenstate (E i) x (μ i)) (hμ : Function.Injective μ) :
    ∀ n : ℕ, ∀ (s : Finset ι), s.card = n →
      ∀ (c : ι → ℂ), ∑ i ∈ s, c i • E i = 0 → ∀ i ∈ s, c i = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard c hc i hi
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact False.elim (Finset.notMem_empty i hi)
    · obtain ⟨i₀, hi₀⟩ := hne
      let t : Finset ι := s.erase i₀
      have ht_card : t.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hi₀
      have hsum_t : ∑ j ∈ t, (c j * (μ j - μ i₀)) • E j = 0 := by
        refine DFunLike.ext _ _ fun y ↦ ?_
        have happly : (∑ j ∈ s, c j • E j) (y * (x - algebraMap ℂ A (μ i₀))) = 0 := by
          rw [hc]; rfl
        have hexpand : ∀ j : ι, E j (y * (x - algebraMap ℂ A (μ i₀))) =
            (μ j - μ i₀) * E j y := fun j ↦ by
          rw [mul_sub, map_sub, (hE j).apply_mul y, Algebra.algebraMap_eq_smul_one,
            mul_smul_comm, mul_one, map_smul, smul_eq_mul, sub_mul]
        rw [weakDual_sum_apply] at happly
        rw [← Finset.add_sum_erase s _ hi₀] at happly
        change c i₀ * E i₀ (y * (x - algebraMap ℂ A (μ i₀))) +
            ∑ j ∈ t, c j * E j (y * (x - algebraMap ℂ A (μ i₀))) = 0 at happly
        simp only [hexpand, sub_self, zero_mul, mul_zero, zero_add] at happly
        rw [weakDual_sum_apply]
        change ∑ j ∈ t, (c j * (μ j - μ i₀)) * E j y = 0
        simpa only [mul_assoc] using happly
      have hc_t : ∀ j ∈ t, c j = 0 := fun j hj ↦ by
        have hmul0 := ih t.card ht_card t rfl (fun j ↦ c j * (μ j - μ i₀)) hsum_t j hj
        have hne_idx : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hdiff : μ j - μ i₀ ≠ 0 := sub_ne_zero.mpr (hμ.ne hne_idx)
        exact (mul_eq_zero.mp hmul0).resolve_right hdiff
      have hci₀ : c i₀ = 0 := by
        have h1 : (∑ j ∈ s, c j • E j) 1 = 0 := by rw [hc]; rfl
        rw [weakDual_sum_apply, ← Finset.add_sum_erase s _ hi₀] at h1
        have hsum0 : ∑ j ∈ t, (c j • E j) 1 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            change c j * E j 1 = 0
            rw [hc_t j hj, zero_mul]
        change c i₀ * E i₀ 1 + ∑ j ∈ t, (c j • E j) 1 = 0 at h1
        rw [hsum0, add_zero, TauCeti.map_one_of_mem_stateSpace (hE i₀).mem_stateSpace,
          mul_one] at h1
        exact h1
      by_cases his : i = i₀
      · subst his; exact hci₀
      · exact hc_t i (Finset.mem_erase.mpr ⟨his, hi⟩)

/-- Any family of eigenstates of `x` with pairwise distinct eigenvalues is linearly
independent. -/
theorem linearIndependent_of_isEigenstate {ι : Type*} {x : A}
    {E : ι → WeakDual ℂ A} {μ : ι → ℂ}
    (hE : ∀ i, IsEigenstate (E i) x (μ i)) (hμ : Function.Injective μ) :
    LinearIndependent ℂ E :=
  linearIndependent_iff'.mpr fun s c hc i hi ↦
    linearIndependent_finset_card hE hμ s.card s rfl c hc i hi

/-- Any set of eigenstates of `x` having distinct eigenvalues is linearly independent. -/
theorem linearIndependent_set_of_isEigenstate {x : A} {S : Set (WeakDual ℂ A)}
    (hS : ∀ E ∈ S, ∃ μ : ℂ, IsEigenstate E x μ)
    (hdistinct : ∀ E₁ ∈ S, ∀ E₂ ∈ S, ∀ μ : ℂ,
      IsEigenstate E₁ x μ → IsEigenstate E₂ x μ → E₁ = E₂) :
    LinearIndependent ℂ (Subtype.val : S → WeakDual ℂ A) := by
  let μ : S → ℂ := fun E ↦ E.1 x
  have hE : ∀ E : S, IsEigenstate E.1 x (μ E) := fun E ↦ by
    obtain ⟨ν, hν⟩ := hS E.1 E.2
    have hEq : ν = μ E := hν.apply_self.symm
    exact hEq ▸ hν
  have hμ : Function.Injective μ := fun E₁ E₂ hEq ↦ by
    apply Subtype.ext
    exact hdistinct E₁.1 E₁.2 E₂.1 E₂.2 (μ E₁) (hE E₁) (hEq ▸ hE E₂)
  exact linearIndependent_of_isEigenstate hE hμ

end LinearIndependence

end Papers.arxiv_2102_07049
