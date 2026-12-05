module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Laplace Expansion
-/
public section

namespace Papers.arxiv_2112_00792

open Matrix Set.powersetCard

section Laplace

variable {R : Type*} [CommRing R]

/-- The complement of a `p`-element subset of `Fin (p + q)` as a `q`-element subset. -/
noncomputable def powersetCardCompl {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Set.powersetCard (Fin (p + q)) q :=
  ⟨s.valᶜ, by
    change s.valᶜ.card = q
    rw [Finset.card_compl, Fintype.card_fin]
    have hs : s.val.card = p := s.2
    omega⟩

/-- The strictly increasing enumeration of `s : Set.powersetCard (Fin (p + q)) p`. -/
noncomputable def embLeft {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Fin p ↪o Fin (p + q) :=
  Set.powersetCard.ofFinEmbEquiv.symm s

/-- The strictly increasing enumeration of the complement of `s`. -/
noncomputable def embRight {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Fin q ↪o Fin (p + q) :=
  Set.powersetCard.ofFinEmbEquiv.symm (powersetCardCompl s)

theorem mem_range_embLeft {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p)
    (x : Fin (p + q)) : x ∈ Set.range (embLeft s) ↔ x ∈ s.val :=
  Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x

theorem mem_range_embRight {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p)
    (x : Fin (p + q)) : x ∈ Set.range (embRight s) ↔ x ∉ s.val := by
  rw [embRight, Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  change x ∈ s.valᶜ ↔ x ∉ s.val
  exact Finset.mem_compl

/-- The shuffle bijection `Fin p ⊕ Fin q ≃ Fin (p + q)` sending the left block to `s` and the
right block to `sᶜ`, each in increasing order. -/
noncomputable def shuffleEquiv {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Fin p ⊕ Fin q ≃ Fin (p + q) := by
  refine Equiv.ofBijective (Sum.elim (embLeft s) (embRight s)) ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl i' => exact congrArg Sum.inl ((embLeft s).injective hab)
      | inr j' =>
        dsimp only [Sum.elim] at hab
        have h1 : embLeft s i ∈ s.val := (mem_range_embLeft s _).1 ⟨i, rfl⟩
        have h2 : embRight s j' ∉ s.val := (mem_range_embRight s _).1 ⟨j', rfl⟩
        exact absurd (hab ▸ h1) h2
    | inr j =>
      cases b with
      | inl i' =>
        dsimp only [Sum.elim] at hab
        have h1 : embLeft s i' ∈ s.val := (mem_range_embLeft s _).1 ⟨i', rfl⟩
        have h2 : embRight s j ∉ s.val := (mem_range_embRight s _).1 ⟨j, rfl⟩
        exact absurd (hab.symm ▸ h1) h2
      | inr j' => exact congrArg Sum.inr ((embRight s).injective hab)
  · intro x
    by_cases hx : x ∈ s.val
    · rcases (mem_range_embLeft s x).2 hx with ⟨i, hi⟩
      exact ⟨Sum.inl i, hi⟩
    · rcases (mem_range_embRight s x).2 hx with ⟨j, hj⟩
      exact ⟨Sum.inr j, hj⟩

private theorem shuffleEquiv_inl {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) (i : Fin p) :
    shuffleEquiv s (Sum.inl i) = embLeft s i := by
  rfl

private theorem shuffleEquiv_inr {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) (j : Fin q) :
    shuffleEquiv s (Sum.inr j) = embRight s j := by
  rfl

/-- The shuffle permutation in `Equiv.Perm (Fin (p + q))` associated to `s`. -/
noncomputable def shufflePerm {p q : ℕ} (s : Set.powersetCard (Fin (p + q)) p) :
    Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans (shuffleEquiv s)

/-- The canonical first-`p` subset `{0, ..., p - 1} ⊆ Fin (p + q)`. -/
noncomputable def firstSubset (p q : ℕ) : Set.powersetCard (Fin (p + q)) p :=
  Set.powersetCard.ofFinEmbEquiv (Fin.castAddOrderEmb q)

theorem embLeft_firstSubset (p q : ℕ) :
    embLeft (firstSubset p q) = Fin.castAddOrderEmb q :=
  Equiv.symm_apply_apply _ _

theorem embRight_firstSubset (p q : ℕ) :
    embRight (firstSubset p q) = Fin.natAddOrderEmb p := by
  have h : powersetCardCompl (firstSubset p q) =
      Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb p) := by
    apply Subtype.ext
    ext x
    have hmem : x ∈ (Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb p)).val ↔
        x ∈ Set.range (Fin.natAddOrderEmb p : Fin q ↪o Fin (p + q)) := by
      have h1 := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb p)) x
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    rw [hmem]
    change x ∈ (firstSubset p q).valᶜ ↔ _
    rw [Finset.mem_compl, ← mem_range_embLeft, embLeft_firstSubset]
    simp only [Set.mem_range, Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply]
    constructor
    · intro hx
      have hge : p ≤ (x : ℕ) := by
        by_contra hlt
        push Not at hlt
        exact hx ⟨⟨x, hlt⟩, Fin.ext rfl⟩
      exact ⟨⟨(x : ℕ) - p, by omega⟩, Fin.ext (by simp; omega)⟩
    · rintro ⟨j, rfl⟩ ⟨i, hi⟩
      have hval := congrArg Fin.val hi
      simp at hval
      omega
  rw [embRight, h, Equiv.symm_apply_apply]

theorem shufflePerm_firstSubset (p q : ℕ) :
    shufflePerm (firstSubset p q) = 1 := by
  refine Equiv.ext fun x => ?_
  simp only [shufflePerm, Equiv.trans_apply, Equiv.Perm.one_apply]
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  cases y with
  | inl i =>
    change embLeft (firstSubset p q) i = finSumFinEquiv (Sum.inl i)
    rw [embLeft_firstSubset]
    rfl
  | inr j =>
    change embRight (firstSubset p q) j = finSumFinEquiv (Sum.inr j)
    rw [embRight_firstSubset]
    rfl

/-- **Generalized Laplace expansion along the first `p` columns vs. the last `q` columns.** -/
theorem det_laplace_cols {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    M.det = ∑ s : Set.powersetCard (Fin (p + q)) p,
      ((Equiv.Perm.sign (shufflePerm s) : ℤ) : R) *
        (M.submatrix (embLeft s) (Fin.castAdd q)).det *
        (M.submatrix (embRight s) (Fin.natAdd p)).det := by
  classical
  -- Bijection between `(s, π₁, π₂)` and `Perm (Fin (p + q))`.
  let φ : Set.powersetCard (Fin (p + q)) p × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) →
      Equiv.Perm (Fin (p + q)) :=
    fun ⟨s, π₁, π₂⟩ =>
      (finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr π₁ π₂).trans finSumFinEquiv)).trans
        (shufflePerm s)
  have hφ_apply_inl : ∀ s π₁ π₂ (i : Fin p),
      φ (s, π₁, π₂) (Fin.castAdd q i) = embLeft s (π₁ i) := by
    intro s π₁ π₂ i
    have hc : Fin.castAdd q i = finSumFinEquiv (Sum.inl i) := rfl
    simp only [φ, shufflePerm, Equiv.trans_apply, hc, Equiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inl, shuffleEquiv_inl]
  have hφ_apply_inr : ∀ s π₁ π₂ (j : Fin q),
      φ (s, π₁, π₂) (Fin.natAdd p j) = embRight s (π₂ j) := by
    intro s π₁ π₂ j
    have hc : Fin.natAdd p j = finSumFinEquiv (Sum.inr j) := rfl
    simp only [φ, shufflePerm, Equiv.trans_apply, hc, Equiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inr, shuffleEquiv_inr]
  have hφ_sign : ∀ s π₁ π₂,
      Equiv.Perm.sign (φ (s, π₁, π₂)) =
        Equiv.Perm.sign (shufflePerm s) * Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ := by
    intro s π₁ π₂
    change Equiv.Perm.sign (shufflePerm s *
      (finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr π₁ π₂).trans finSumFinEquiv))) = _
    rw [map_mul]
    have hconj : Equiv.Perm.sign
        (finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr π₁ π₂).trans finSumFinEquiv)) =
        Equiv.Perm.sign (Equiv.Perm.sumCongr π₁ π₂) := by
      have h1 : finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr π₁ π₂).trans finSumFinEquiv) =
          Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr π₁ π₂) := rfl
      rw [h1, Equiv.Perm.sign_permCongr]
    rw [hconj, Equiv.Perm.sign_sumCongr, mul_assoc]
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨s₁, π₁, π₂⟩ ⟨s₂, τ₁, τ₂⟩ hEq
      have hs : s₁ = s₂ := by
        apply Subtype.ext
        ext x
        rw [← mem_range_embLeft, ← mem_range_embLeft]
        constructor
        · rintro ⟨i, rfl⟩
          have h1 := congrArg (fun f : Equiv.Perm (Fin (p + q)) =>
            f (Fin.castAdd q (π₁.symm i))) hEq
          rw [hφ_apply_inl, hφ_apply_inl, Equiv.apply_symm_apply] at h1
          exact ⟨τ₁ (π₁.symm i), h1.symm⟩
        · rintro ⟨i, rfl⟩
          have h1 := congrArg (fun f : Equiv.Perm (Fin (p + q)) =>
            f (Fin.castAdd q (τ₁.symm i))) hEq
          rw [hφ_apply_inl, hφ_apply_inl, Equiv.apply_symm_apply] at h1
          exact ⟨π₁ (τ₁.symm i), h1⟩
      subst hs
      have hπ₁ : π₁ = τ₁ := by
        refine Equiv.ext fun i => ?_
        have h1 := congrArg (fun f : Equiv.Perm (Fin (p + q)) => f (Fin.castAdd q i)) hEq
        rw [hφ_apply_inl, hφ_apply_inl] at h1
        exact (embLeft s₁).injective h1
      have hπ₂ : π₂ = τ₂ := by
        refine Equiv.ext fun j => ?_
        have h1 := congrArg (fun f : Equiv.Perm (Fin (p + q)) => f (Fin.natAdd p j)) hEq
        rw [hφ_apply_inr, hφ_apply_inr] at h1
        exact (embRight s₁).injective h1
      subst hπ₁; subst hπ₂; rfl
    · intro σ
      let S : Finset (Fin (p + q)) := Finset.univ.image (fun i : Fin p => σ (Fin.castAdd q i))
      have hS_card : S.card = p := by
        have hinj : Function.Injective (fun i : Fin p => σ (Fin.castAdd q i)) :=
          σ.injective.comp (Fin.castAdd_injective p q)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let s : Set.powersetCard (Fin (p + q)) p := ⟨S, hS_card⟩
      let ψ : Equiv.Perm (Fin p ⊕ Fin q) :=
        finSumFinEquiv.trans (σ.trans (shuffleEquiv s).symm)
      have hψ_inl : ∀ i : Fin p, ∃ i', ψ (Sum.inl i) = Sum.inl i' := by
        intro i
        have hmem : σ (Fin.castAdd q i) ∈ s.val :=
          Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
        rcases (mem_range_embLeft s _).2 hmem with ⟨i', hi'⟩
        refine ⟨i', ?_⟩
        apply (shuffleEquiv s).injective
        simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]
        exact hi'.symm
      have hψ_inr : ∀ j : Fin q, ∃ j', ψ (Sum.inr j) = Sum.inr j' := by
        intro j
        have hnotmem : σ (Fin.natAdd p j) ∉ s.val := by
          intro hm
          rcases Finset.mem_image.1 hm with ⟨i, _, hi⟩
          have hEq := σ.injective hi
          have hval := congrArg Fin.val hEq
          simp at hval
          omega
        rcases (mem_range_embRight s _).2 hnotmem with ⟨j', hj'⟩
        refine ⟨j', ?_⟩
        apply (shuffleEquiv s).injective
        simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply]
        exact hj'.symm
      let π₁Fun : Fin p → Fin p := fun i => (hψ_inl i).choose
      let π₂Fun : Fin q → Fin q := fun j => (hψ_inr j).choose
      have hπ₁_spec : ∀ i, ψ (Sum.inl i) = Sum.inl (π₁Fun i) := fun i => (hψ_inl i).choose_spec
      have hπ₂_spec : ∀ j, ψ (Sum.inr j) = Sum.inr (π₂Fun j) := fun j => (hψ_inr j).choose_spec
      have hπ₁_inj : Function.Injective π₁Fun := fun a b hab =>
        Sum.inl.inj (ψ.injective
          ((hπ₁_spec a).trans ((congrArg Sum.inl hab).trans (hπ₁_spec b).symm)))
      have hπ₂_inj : Function.Injective π₂Fun := fun a b hab =>
        Sum.inr.inj (ψ.injective
          ((hπ₂_spec a).trans ((congrArg Sum.inr hab).trans (hπ₂_spec b).symm)))
      let π₁ : Equiv.Perm (Fin p) :=
        Equiv.ofBijective π₁Fun (Finite.injective_iff_bijective.1 hπ₁_inj)
      let π₂ : Equiv.Perm (Fin q) :=
        Equiv.ofBijective π₂Fun (Finite.injective_iff_bijective.1 hπ₂_inj)
      refine ⟨(s, π₁, π₂), ?_⟩
      refine Equiv.ext fun x => ?_
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
      cases y with
      | inl i =>
        change φ (s, π₁, π₂) (Fin.castAdd q i) = σ (Fin.castAdd q i)
        rw [hφ_apply_inl]
        have h1 := congrArg (shuffleEquiv s) (hπ₁_spec i)
        rw [shuffleEquiv_inl] at h1
        simpa [ψ, π₁] using h1.symm
      | inr j =>
        change φ (s, π₁, π₂) (Fin.natAdd p j) = σ (Fin.natAdd p j)
        rw [hφ_apply_inr]
        have h1 := congrArg (shuffleEquiv s) (hπ₂_spec j)
        rw [shuffleEquiv_inr] at h1
        simpa [ψ, π₂] using h1.symm
  -- Reindex the Leibniz determinant sum along `φ`.
  rw [Matrix.det_apply']
  rw [← Equiv.sum_comp (Equiv.ofBijective φ hφ_bij)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Matrix.det_apply', Matrix.det_apply', mul_assoc, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ => ?_
  change ((Equiv.Perm.sign (φ (s, π₁, π₂)) : ℤ) : R) *
      (∏ k : Fin (p + q), M (φ (s, π₁, π₂) k) k) = _
  rw [hφ_sign, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul]
  rw [Fin.prod_univ_add]
  have hprod1 : ∏ i : Fin p, M (φ (s, π₁, π₂) (Fin.castAdd q i)) (Fin.castAdd q i) =
      ∏ i : Fin p, (M.submatrix (embLeft s) (Fin.castAdd q)) (π₁ i) i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hφ_apply_inl]; rfl
  have hprod2 : ∏ j : Fin q, M (φ (s, π₁, π₂) (Fin.natAdd p j)) (Fin.natAdd p j) =
      ∏ j : Fin q, (M.submatrix (embRight s) (Fin.natAdd p)) (π₂ j) j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hφ_apply_inr]; rfl
  rw [hprod1, hprod2]
  ring

/-- **Generalized Laplace expansion along the first `p` rows vs. the last `q` rows.** -/
theorem det_laplace_rows {p q : ℕ} (M : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    M.det = ∑ s : Set.powersetCard (Fin (p + q)) p,
      ((Equiv.Perm.sign (shufflePerm s) : ℤ) : R) *
        (M.submatrix (Fin.castAdd q) (embLeft s)).det *
        (M.submatrix (Fin.natAdd p) (embRight s)).det := by
  rw [← Matrix.det_transpose, det_laplace_cols]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_transpose (Mᵀ.submatrix (embLeft s) (Fin.castAdd q)),
    ← Matrix.det_transpose (Mᵀ.submatrix (embRight s) (Fin.natAdd p))]
  rfl

end Laplace

/-! ### Partitions, Tableaux, and Bideterminants -/

end Papers.arxiv_2112_00792
