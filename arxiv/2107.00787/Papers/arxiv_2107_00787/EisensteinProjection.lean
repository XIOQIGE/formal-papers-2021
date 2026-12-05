module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2107_00787.ModularIdentities
import Papers.arxiv_2107_00787.DivisorIdentities
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Projection
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Span
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension

/-!
# Canonical Eisenstein Projections and Twist Closure

This module defines the unified canonical Eisenstein submodule `eisensteinSubmodule` and projection
`eisensteinPart` on `ModularForm ((Gamma1 N).map (mapGL ℝ)) k` for all integer weights `k ≥ 2`
(combining `TauCeti.EisensteinSeries.congruenceEisensteinSubspace` for `k ≥ 3` and
`TauCeti.EisensteinSeries.congruenceG2Subspace` for `k = 2`), establishes prime-2 Hecke recurrences
for twisted divisor sums, and proves closure of `paperEis` and `correctedE2At` under the mod-8
indicator twists, level restriction, and `levelRaise 4`.

## Main declarations

* `Papers.arxiv_2107_00787.eisensteinSubmodule`, `eisensteinPart`: unified canonical Eisenstein
  subspace and projection `f ↦ f^E` along `S_k(Γ₁(N))` for all `2 ≤ k`.
* `Papers.arxiv_2107_00787.psi8Eis_mem_eisensteinSubmodule`: membership of `psi8Eis` in
  `eisensteinSubmodule` across all weights `2 ≤ (a + b) / 2`.
* `Papers.arxiv_2107_00787.twist_indDivPow_paperEis_mem`, `twist_indDivPow_correctedE2At_mem`,
  `twist_indDiv2Chi4_paperEis_mem`: closure of `paperEis` and `correctedE2At` under the `ZMod 8`
  twists decomposing `indicatorMod8 (a + 3b)`.
* `Papers.arxiv_2107_00787.restrict_paperEis_eq`, `levelRaise_four_paperEis_eq`,
  `restrict_correctedE2At_eq`, `levelRaise_four_correctedE2At_eq`: level-raising and restriction
  identities on `Γ₁(12) → Γ₁(48)`.

## Source correspondence

* Section 1 (`f^E` Eisenstein component) and Sections 2, 4 (`paperEis`, `correctedE2At`, `psi8Eis`).

## Formalization notes

None.
-/

public section

open Complex Real Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators ModularForm UpperHalfPlane ArithmeticFunction.sigma

namespace Papers.arxiv_2107_00787

/-! ### Unified Canonical Eisenstein Submodule and Projection (`k ≥ 2`) -/

/-- Canonical Eisenstein submodule of `ModularForm ((Gamma1 N).map (mapGL ℝ)) k` for `2 ≤ k`,
combining `congruenceEisensteinSubspace` (`3 ≤ k`) and `congruenceG2Subspace` (`k = 2`). -/
noncomputable def eisensteinSubmodule {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k) :
    Submodule ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  if hk3 : 3 ≤ k then
    TauCeti.EisensteinSeries.congruenceEisensteinSubspace (Gamma_le_Gamma1 N) hk3
  else
    (by omega : 2 = k) ▸ TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N)

/-- Unfolding `eisensteinSubmodule` for weights `3 ≤ k`. -/
theorem eisensteinSubmodule_of_three_le {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k) (hk3 : 3 ≤ k) :
    eisensteinSubmodule (N := N) hk =
      TauCeti.EisensteinSeries.congruenceEisensteinSubspace (Gamma_le_Gamma1 N) hk3 := by
  rw [eisensteinSubmodule, dite_eq_left hk3]

/-- Unfolding `eisensteinSubmodule` at weight `2`. -/
theorem eisensteinSubmodule_two (N : ℕ) [NeZero N] :
    eisensteinSubmodule (N := N) (k := 2) (le_refl 2) =
      TauCeti.EisensteinSeries.congruenceG2Subspace (Gamma_le_Gamma1 N) := by
  rw [eisensteinSubmodule, dite_eq_right (by omega : ¬ (3 : ℤ) ≤ 2)]

/-- Direct-sum complementarity `M_k(Γ₁(N)) = E_k(Γ₁(N)) ⊕ S_k(Γ₁(N))` for all `2 ≤ k`. -/
theorem isCompl_eisensteinSubmodule_cuspFormSubmodule {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k) :
    IsCompl (eisensteinSubmodule (N := N) hk)
      (ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k) := by
  by_cases hk3 : 3 ≤ k
  · rw [eisensteinSubmodule_of_three_le hk hk3]
    exact TauCeti.EisensteinSeries.isCompl_congruenceEisensteinSubspace_cuspFormSubmodule
      (Gamma_le_Gamma1 N) hk3
  · obtain rfl : k = 2 := by omega
    rw [eisensteinSubmodule_two]
    exact TauCeti.EisensteinSeries.isCompl_congruenceG2Subspace_cuspFormSubmodule
      (Gamma_le_Gamma1 N)

/-- Canonical Eisenstein projection `f ↦ f^E` along `S_k(Γ₁(N))` for all `2 ≤ k`. -/
noncomputable def eisensteinPart {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  (eisensteinSubmodule hk).projection
    (ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k)
    (isCompl_eisensteinSubmodule_cuspFormSubmodule hk)

/-- The Eisenstein part lies in `eisensteinSubmodule`. -/
theorem eisensteinPart_mem_eisensteinSubmodule {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    eisensteinPart hk f ∈ eisensteinSubmodule hk :=
  Submodule.projection_apply_mem (isCompl_eisensteinSubmodule_cuspFormSubmodule hk) f

/-- `f - f^E` is a cusp form. -/
theorem sub_eisensteinPart_mem_cuspFormSubmodule {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    f - eisensteinPart hk f ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k := by
  have hcomp := isCompl_eisensteinSubmodule_cuspFormSubmodule (N := N) hk
  rw [eisensteinPart, ← Submodule.projection_eq_self_sub_projection hcomp f]
  exact Submodule.projection_apply_mem hcomp.symm f

/-- Uniqueness of the Eisenstein part: if `e ∈ E_k(Γ₁(N))` and `f - e ∈ S_k(Γ₁(N))`, then
`eisensteinPart hk f = e`. -/
theorem eisensteinPart_eq_of_mem_of_sub_cusp {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    {f e : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (he : e ∈ eisensteinSubmodule hk)
    (hc : f - e ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k) :
    eisensteinPart hk f = e := by
  have hsplit : f = e + (f - e) := by abel
  rw [hsplit, map_add, eisensteinPart,
    Submodule.projection_apply_of_mem_left _ he,
    Submodule.projection_apply_right _ ⟨f - e, hc⟩, add_zero]

/-! ### Subspace Membership, Linearity, and `q`-Expansion Helpers -/

theorem mcast_mem_eisensteinSubmodule {N : ℕ} [NeZero N] {k₁ k₂ : ℤ} (hk₁ : 2 ≤ k₁)
    (hk₂ : 2 ≤ k₂) (h : k₁ = k₂) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁}
    (hf : f ∈ eisensteinSubmodule hk₁) :
    ModularForm.mcast h f ∈ eisensteinSubmodule hk₂ := by
  subst h; exact hf

theorem paperEis_mem_eisensteinSubmodule {N u v m t : ℕ} [NeZero N] (hm : 2 ≤ m)
    {ε : DirichletCharacter ℂ u} {ψ : DirichletCharacter ℂ v}
    (hε : ε.IsPrimitive) (hψ : ψ.IsPrimitive) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) (htuv : t * (u * v) ∣ N) (B : ℂ) :
    paperEis (N := N) m t hm ε ψ htuv B ∈ eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) := by
  by_cases hm3 : 3 ≤ (m : ℤ)
  · rw [eisensteinSubmodule_of_three_le _ hm3, paperEis_of_three_le m t hm hm3]
    open TauCeti.EisensteinSeries in
    exact Submodule.smul_mem _ _
      (normalizedCharEisensteinSeriesMFRaise_mem_congruenceEisensteinSubspace ε ψ hm3 htuv)
  · obtain rfl : m = 2 := by omega
    rw [eisensteinSubmodule_two, paperEis_two]
    let idx : TauCeti.EisensteinSeries.CharIndex N 2 :=
      ⟨u, v, t, ε, ψ, hε, hψ, by simpa using hpar, htuv⟩
    have hw := idx.weightTwoForm_mem_congruenceG2Subspace
    rw [idx.weightTwoForm_of_ne_one (h2 rfl)] at hw
    exact Submodule.smul_mem _ _ hw

theorem correctedE2At_mem_eisensteinSubmodule (N d : ℕ) [NeZero N] (hd : d ∣ N) :
    correctedE2At N d hd ∈ eisensteinSubmodule (k := 2) (le_refl 2) := by
  rw [eisensteinSubmodule_two]
  have h := correctedE2At_mem_weightTwoEisensteinSubspace N d hd
  rw [TauCeti.weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace] at h
  exact h

theorem psi8Eis_mem_eisensteinSubmodule {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    psi8Eis a b hab4 hab ∈
      eisensteinSubmodule (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2) := by
  obtain ⟨t, ht⟩ := hab
  by_cases h6 : 6 ≤ a + b
  · have hw : 3 ≤ (((a + b) / 2 : ℕ) : ℤ) := by omega
    have h := psi8Eis_mem_eisensteinSubspace h6 ⟨t, ht⟩ hw
    rw [TauCeti.eisensteinSubspace_eq_comap_congruenceEisensteinSubspace, Submodule.mem_comap,
      Submodule.coe_subtype] at h
    dsimp only at h
    have he : ModularForm.mcast (by omega : (a + b : ℤ) / 2 = (((a + b) / 2 : ℕ) : ℤ))
        (psi8Eis a b hab4 ⟨t, ht⟩) ∈
        eisensteinSubmodule (by omega : (2 : ℤ) ≤ (((a + b) / 2 : ℕ) : ℤ)) := by
      rwa [eisensteinSubmodule_of_three_le _ hw]
    have hback := mcast_mem_eisensteinSubmodule _ (by omega)
      (by omega : (((a + b) / 2 : ℕ) : ℤ) = (a + b : ℤ) / 2) he
    have hmcast : ModularForm.mcast (by omega : (((a + b) / 2 : ℕ) : ℤ) = (a + b : ℤ) / 2)
        (ModularForm.mcast (by omega : (a + b : ℤ) / 2 = (((a + b) / 2 : ℕ) : ℤ))
          (psi8Eis a b hab4 ⟨t, ht⟩)) = psi8Eis a b hab4 ⟨t, ht⟩ := by
      ext τ; rfl
    rwa [hmcast] at hback
  · have h4eq : a + b = 4 := by omega
    have h := psi8Eis_mem_weightTwoEisensteinSubspace h4eq ⟨t, ht⟩
    rw [TauCeti.weightTwoEisensteinSubspace_eq_comap_congruenceG2Subspace, Submodule.mem_comap,
      Submodule.coe_subtype] at h
    dsimp only at h
    have he : ModularForm.mcast (by omega : (a + b : ℤ) / 2 = 2) (psi8Eis a b hab4 ⟨t, ht⟩) ∈
        eisensteinSubmodule (k := 2) (le_refl 2) := by
      rwa [eisensteinSubmodule_two]
    have hback := mcast_mem_eisensteinSubmodule (le_refl 2) (by omega)
      (by omega : (2 : ℤ) = (a + b : ℤ) / 2) he
    have hmcast : ModularForm.mcast (by omega : (2 : ℤ) = (a + b : ℤ) / 2)
        (ModularForm.mcast (by omega : (a + b : ℤ) / 2 = 2)
          (psi8Eis a b hab4 ⟨t, ht⟩)) = psi8Eis a b hab4 ⟨t, ht⟩ := by
      ext τ; rfl
    rwa [hmcast] at hback

theorem twist_mem_cuspFormSubmodule {N M L : ℕ} [NeZero M] {k : ℤ} (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist Φ hNL hML f ∈
      ModularForm.cuspFormSubmodule ((Gamma1 L).map (mapGL ℝ)) k := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨CuspForm.twist Φ hNL hML g, (ModularForm.twist_coe_cuspForm Φ hNL hML g).symm⟩

theorem levelRaise_mem_cuspFormSubmodule {N d : ℕ} [NeZero d] {k : ℤ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) f ∈
      ModularForm.cuspFormSubmodule ((Gamma1 (d * N)).map (mapGL ℝ)) k := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) g, ?_⟩
  ext τ
  change TauCeti.CuspForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) g τ =
    TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d)
      (CuspForm.toModularFormₗ g) τ
  rw [TauCeti.CuspForm.levelRaise_apply, TauCeti.ModularForm.levelRaise_apply]
  rfl

theorem eq_of_qExpansion_coeff_eq {N : ℕ} {k : ℤ}
    {f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (h : ∀ n : ℕ, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g := by
  apply ModularForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  ext n; exact h n

theorem qExpansion_add_coeff {N : ℕ} {k : ℤ}
    (f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(f + g)).coeff n = (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n := by
  rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N), map_add,
    TauCeti.ModularForm.qExpansionLinearMap_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply, map_add]

theorem qExpansion_sub_coeff {N : ℕ} {k : ℤ}
    (f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(f - g)).coeff n = (qExpansion 1 f).coeff n - (qExpansion 1 g).coeff n := by
  rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N), map_sub,
    TauCeti.ModularForm.qExpansionLinearMap_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply, map_sub]

theorem qExpansion_smul_coeff {N : ℕ} {k : ℤ} (c : ℂ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(c • f)).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N), map_smul,
    TauCeti.ModularForm.qExpansionLinearMap_apply]
  simp

theorem twist_add_right {N M L : ℕ} [NeZero M] {k : ℤ} (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist Φ hNL hML (f + g) =
      ModularForm.twist Φ hNL hML f + ModularForm.twist Φ hNL hML g := by
  rw [← ModularForm.twistₗ_apply, map_add, ModularForm.twistₗ_apply, ModularForm.twistₗ_apply]

theorem twist_sub_right {N M L : ℕ} [NeZero M] {k : ℤ} (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist Φ hNL hML (f - g) =
      ModularForm.twist Φ hNL hML f - ModularForm.twist Φ hNL hML g := by
  rw [← ModularForm.twistₗ_apply, map_sub, ModularForm.twistₗ_apply, ModularForm.twistₗ_apply]

theorem twist_smul_right {N M L : ℕ} [NeZero M] {k : ℤ} (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (c : ℂ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist Φ hNL hML (c • f) = c • ModularForm.twist Φ hNL hML f := by
  rw [← ModularForm.twistₗ_apply, map_smul, ModularForm.twistₗ_apply]

theorem restrict_add_form {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h𝒢 : 𝒢' ≤ 𝒢}
    (f g : ModularForm 𝒢 k) :
    (f + g).restrict h𝒢 = f.restrict h𝒢 + g.restrict h𝒢 := by
  ext τ; rfl

theorem restrict_sub_form {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {h𝒢 : 𝒢' ≤ 𝒢}
    (f g : ModularForm 𝒢 k) :
    (f - g).restrict h𝒢 = f.restrict h𝒢 - g.restrict h𝒢 := by
  ext τ; rfl

theorem restrict_smul_form {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne] [𝒢'.HasDetOne]
    {k : ℤ} {h𝒢 : 𝒢' ≤ 𝒢} (c : ℂ) (f : ModularForm 𝒢 k) :
    (c • f).restrict h𝒢 = c • f.restrict h𝒢 := by
  ext τ; rfl

theorem levelRaise_add_form {N d : ℕ} [NeZero d] {k : ℤ}
    (f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) (f + g) =
      TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) f +
        TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) g := by
  rw [← TauCeti.ModularForm.levelRaiseₗ_apply, map_add,
    TauCeti.ModularForm.levelRaiseₗ_apply, TauCeti.ModularForm.levelRaiseₗ_apply]

theorem levelRaise_sub_form {N d : ℕ} [NeZero d] {k : ℤ}
    (f g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) (f - g) =
      TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) f -
        TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) g := by
  rw [← TauCeti.ModularForm.levelRaiseₗ_apply, map_sub,
    TauCeti.ModularForm.levelRaiseₗ_apply, TauCeti.ModularForm.levelRaiseₗ_apply]

theorem levelRaise_smul_form {N d : ℕ} [NeZero d] {k : ℤ} (c : ℂ)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) (c • f) =
      c • TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) f := by
  rw [← TauCeti.ModularForm.levelRaiseₗ_apply, map_smul, TauCeti.ModularForm.levelRaiseₗ_apply]

theorem twist_add_left {N M L : ℕ} [NeZero M] {k : ℤ} (Φ₁ Φ₂ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist (Φ₁ + Φ₂) hNL hML f =
      ModularForm.twist Φ₁ hNL hML f + ModularForm.twist Φ₂ hNL hML f := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  rw [qExpansion_add_coeff, ModularForm.qExpansion_twist_coeff,
    ModularForm.qExpansion_twist_coeff, ModularForm.qExpansion_twist_coeff, Pi.add_apply, add_mul]

theorem twist_sub_left {N M L : ℕ} [NeZero M] {k : ℤ} (Φ₁ Φ₂ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist (Φ₁ - Φ₂) hNL hML f =
      ModularForm.twist Φ₁ hNL hML f - ModularForm.twist Φ₂ hNL hML f := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  rw [qExpansion_sub_coeff, ModularForm.qExpansion_twist_coeff,
    ModularForm.qExpansion_twist_coeff, ModularForm.qExpansion_twist_coeff, Pi.sub_apply, sub_mul]

theorem twist_smul_left {N M L : ℕ} [NeZero M] {k : ℤ} (c : ℂ) (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm.twist (c • Φ) hNL hML f = c • ModularForm.twist Φ hNL hML f := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  rw [qExpansion_smul_coeff, ModularForm.qExpansion_twist_coeff,
    ModularForm.qExpansion_twist_coeff, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem twist_mcast {N M L : ℕ} [NeZero M] {k₁ k₂ : ℤ} (h : k₁ = k₂) (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L) (hML : M * M ∣ L) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁) :
    ModularForm.twist Φ hNL hML (ModularForm.mcast h f) =
      ModularForm.mcast h (ModularForm.twist Φ hNL hML f) := by
  subst h; rfl

theorem restrict_mcast {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ : ℤ} (h : k₁ = k₂) {h𝒢 : 𝒢' ≤ 𝒢}
    (f : ModularForm 𝒢 k₁) :
    (ModularForm.mcast h f).restrict h𝒢 = ModularForm.mcast h (f.restrict h𝒢) := by
  subst h; rfl

theorem levelRaise_mcast {N d : ℕ} [NeZero d] {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k₁) :
    TauCeti.ModularForm.levelRaise d (TauCeti.Gamma1_map_le_conjAct_scaleGL N d)
        (ModularForm.mcast h f) =
      ModularForm.mcast h (TauCeti.ModularForm.levelRaise d
        (TauCeti.Gamma1_map_le_conjAct_scaleGL N d) f) := by
  subst h; rfl

/-! ### Prime-2 Hecke Recurrence for `sigmaTwisted` -/

private lemma geom_two_step (x y : ℂ) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 2), x ^ (e + 1 - j) * y ^ j) =
      (x + y) * (∑ j ∈ Finset.range (e + 1), x ^ (e - j) * y ^ j) -
        (x * y) * (if e = 0 then 0 else ∑ j ∈ Finset.range e, x ^ (e - 1 - j) * y ^ j) := by
  cases e with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ e =>
    have hsplit : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 2), x ^ (m + 1 - j) * y ^ j =
        x * (∑ j ∈ Finset.range (m + 1), x ^ (m - j) * y ^ j) + y ^ (m + 1) := fun m ↦ by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]; ring
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [hsplit (e + 1), hsplit e]
    ring

private lemma sigmaTwisted_two_mul {u v k : ℕ} (ε : DirichletCharacter ℂ u)
    (ψ : DirichletCharacter ℂ v) {n : ℕ} (hn : n ≠ 0) :
    sigmaTwisted k ε ψ (2 * n) =
      (ε (2 : ZMod u) + ψ (2 : ZMod v) * (2 : ℂ) ^ k) * sigmaTwisted k ε ψ n -
        (ε (2 : ZMod u) * ψ (2 : ZMod v) * (2 : ℂ) ^ k) *
          (if 2 ∣ n then sigmaTwisted k ε ψ (n / 2) else 0) := by
  set e : ℕ := n.factorization 2
  set m : ℕ := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
  have hcop : ∀ r : ℕ, Nat.Coprime (2 ^ r) m := fun r ↦
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd |>.pow_left r
  have hmul : ∀ r : ℕ, sigmaTwisted k ε ψ (2 ^ r * m) =
      (∑ j ∈ Finset.range (r + 1),
        ε (2 : ZMod u) ^ (r - j) * (ψ (2 : ZMod v) * (2 : ℂ) ^ k) ^ j) *
      sigmaTwisted k ε ψ m := fun r ↦ by
    rw [sigmaTwisted_mul_of_coprime ε ψ (hcop r), sigmaTwisted_prime_pow ε ψ Nat.prime_two,
      Finset.sum_mul]
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.cast_ofNat, mul_pow, ← pow_mul, mul_comm k j]; ring
  have h2n : 2 * n = 2 ^ (e + 1) * m := by rw [hn_eq, pow_succ']; ring
  rw [h2n, hmul (e + 1), hn_eq, hmul e]
  have hrec := geom_two_step (ε (2 : ZMod u)) (ψ (2 : ZMod v) * (2 : ℂ) ^ k) e
  have hdiv : (if 2 ∣ 2 ^ e * m then sigmaTwisted k ε ψ (2 ^ e * m / 2) else 0) =
      (if e = 0 then 0 else ∑ j ∈ Finset.range e,
        ε (2 : ZMod u) ^ (e - 1 - j) * (ψ (2 : ZMod v) * (2 : ℂ) ^ k) ^ j) *
      sigmaTwisted k ε ψ m := by
    cases e with
    | zero =>
      simp only [pow_zero, one_mul, ite_true, zero_mul]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_odd)]
    | succ e =>
      have hdvd : 2 ∣ 2 ^ (e + 1) * m := by
        rw [pow_succ', mul_assoc]; exact dvd_mul_right 2 _
      have hq : 2 ^ (e + 1) * m / 2 = 2 ^ e * m := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [ite_eq_left hdvd, hq, hmul e, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      simp
  rw [hdiv, hrec]
  ring

private lemma sigmaTwisted_two_pow_mul_aux {u v k : ℕ} (ε : DirichletCharacter ℂ u)
    (ψ : DirichletCharacter ℂ v) (r : ℕ) (hr : r ≤ 3) :
    ∃ c₁ c₂ : ℂ, (ε (2 : ZMod u) = 1 → c₁ + c₂ = 1) ∧
      ∀ n : ℕ, n ≠ 0 →
        sigmaTwisted k ε ψ (2 ^ r * n) =
          c₁ * sigmaTwisted k ε ψ n +
            c₂ * (if 2 ∣ n then sigmaTwisted k ε ψ (n / 2) else 0) := by
  set A : ℂ := ε (2 : ZMod u) + ψ (2 : ZMod v) * (2 : ℂ) ^ k
  set B : ℂ := ε (2 : ZMod u) * ψ (2 : ZMod v) * (2 : ℂ) ^ k
  have hstep : ∀ m : ℕ, m ≠ 0 →
      sigmaTwisted k ε ψ (2 * m) =
        A * sigmaTwisted k ε ψ m - B * (if 2 ∣ m then sigmaTwisted k ε ψ (m / 2) else 0) :=
    fun m hm ↦ sigmaTwisted_two_mul ε ψ hm
  have hAB : ε (2 : ZMod u) = 1 → A = 1 + B := fun h ↦ by
    simp only [A, B, h, one_mul]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · exact ⟨1, 0, fun _ ↦ by ring, fun n _ ↦ by simp⟩
  · refine ⟨A, -B, fun h ↦ by rw [hAB h]; ring, fun n hn ↦ ?_⟩
    rw [pow_one, hstep n hn]
    split_ifs <;> ring
  · refine ⟨A ^ 2 - B, -(A * B), fun h ↦ by rw [hAB h]; ring, fun n hn ↦ ?_⟩
    rw [show 2 ^ 2 * n = 2 * (2 * n) by ring, hstep (2 * n) (by omega),
      ite_eq_left (dvd_mul_right 2 n),
      Nat.mul_div_cancel_left _ (by decide), hstep n hn]
    ring
  · refine ⟨A ^ 3 - 2 * A * B, -((A ^ 2 - B) * B), fun h ↦ by rw [hAB h]; ring, fun n hn ↦ ?_⟩
    have h4 : sigmaTwisted k ε ψ (4 * n) =
        (A ^ 2 - B) * sigmaTwisted k ε ψ n -
          (A * B) * (if 2 ∣ n then sigmaTwisted k ε ψ (n / 2) else 0) := by
      rw [show 4 * n = 2 * (2 * n) by ring, hstep (2 * n) (by omega),
        ite_eq_left (dvd_mul_right 2 n),
        Nat.mul_div_cancel_left _ (by decide), hstep n hn]
      ring
    have h2_4n : 2 ∣ 4 * n := ⟨2 * n, by ring⟩
    rw [show 2 ^ 3 * n = 2 * (4 * n) by ring, hstep (4 * n) (by omega),
      ite_eq_left h2_4n, show 4 * n / 2 = 2 * n by omega, h4, hstep n hn]
    ring

private lemma sigma_one_two_pow_mul (r : ℕ) (hr : r ≤ 3) {n : ℕ} (hn : n ≠ 0) :
    (σ 1 (2 ^ r * n) : ℂ) =
      (2 * (2 : ℂ) ^ r - 1) * (σ 1 n : ℂ) -
        (2 * (2 : ℂ) ^ r - 2) * (if 2 ∣ n then (σ 1 (n / 2) : ℂ) else 0) := by
  have hsig : ∀ m : ℕ, sigmaTwisted 1 chi1 chi1 m = (σ 1 m : ℂ) := fun m ↦ by
    rw [sigmaTwisted_def, ArithmeticFunction.sigma_apply]
    simp
  have h1 : chi1 (2 : ZMod 1) = 1 := chi1_apply _
  have hstep : ∀ m : ℕ, m ≠ 0 →
      (σ 1 (2 * m) : ℂ) = 3 * (σ 1 m : ℂ) - 2 * (if 2 ∣ m then (σ 1 (m / 2) : ℂ) else 0) :=
    fun m hm ↦ by
      have h := sigmaTwisted_two_mul (k := 1) chi1 chi1 hm
      rw [hsig, hsig, h1] at h
      have hif : (if 2 ∣ m then sigmaTwisted 1 chi1 chi1 (m / 2) else 0) =
          if 2 ∣ m then (σ 1 (m / 2) : ℂ) else 0 := by
        by_cases h2 : 2 ∣ m
        · rw [ite_eq_left h2, ite_eq_left h2, hsig]
        · rw [ite_eq_right_iff.mpr (absurd · h2), ite_eq_right_iff.mpr (absurd · h2)]
      rw [hif] at h; norm_num at h ⊢; exact h
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · norm_num
  · rw [pow_one]; norm_num [hstep n hn]
  · rw [show 2 ^ 2 * n = 2 * (2 * n) by ring, hstep (2 * n) (by omega),
      ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left _ (by decide), hstep n hn]
    split_ifs <;> norm_num <;> ring
  · have h4 : (σ 1 (4 * n) : ℂ) =
        7 * (σ 1 n : ℂ) - 6 * (if 2 ∣ n then (σ 1 (n / 2) : ℂ) else 0) := by
      rw [show 4 * n = 2 * (2 * n) by ring, hstep (2 * n) (by omega),
        ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left _ (by decide), hstep n hn]
      ring
    have h2_4n : 2 ∣ 4 * n := ⟨2 * n, by ring⟩
    rw [show 2 ^ 3 * n = 2 * (4 * n) by ring, hstep (4 * n) (by omega),
      ite_eq_left h2_4n, show 4 * n / 2 = 2 * n by omega, h4, hstep n hn]
    split_ifs <;> norm_num <;> ring

private lemma two_pow_and_dvd_iff {d e n : ℕ} (hd0 : d ≠ 0) :
    (2 ^ e ∣ n ∧ d ∣ n) ↔ 2 ^ (e - min e (d.factorization 2)) * d ∣ n := by
  set j : ℕ := min e (d.factorization 2)
  set r : ℕ := e - j
  have he_eq : e = r + j := by omega
  have h2j_dvd_d : 2 ^ j ∣ d := (pow_dvd_pow 2 (Nat.min_le_right e _)).trans (Nat.ordProj_dvd d 2)
  obtain ⟨d', hd'⟩ := h2j_dvd_d
  have hcop_d' : r = 0 ∨ ¬ 2 ∣ d' := by
    by_cases hle : e ≤ d.factorization 2
    · left; omega
    · right
      have hj_eq : j = d.factorization 2 := by omega
      have hd'_eq : d' = d / 2 ^ d.factorization 2 := by
        rw [← hj_eq, hd', Nat.mul_div_cancel_left _ (by positivity)]
      rw [hd'_eq]
      exact Nat.not_dvd_ordCompl Nat.prime_two hd0
  constructor
  · rintro ⟨h2e, hd_n⟩
    obtain ⟨q, hq⟩ := hd_n
    have h2r_q : 2 ^ r ∣ q := by
      rcases hcop_d' with hr0 | hd'_odd
      · rw [hr0, pow_zero]; exact one_dvd _
      · rw [hq, hd', mul_assoc, he_eq, pow_add] at h2e
        have h2r_d'q : 2 ^ r ∣ d' * q := by
          have hmul : 2 ^ j * 2 ^ r ∣ 2 ^ j * (d' * q) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using h2e
          exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j)).mp hmul
        have hcop_2r : Nat.Coprime (2 ^ r) d' :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hd'_odd).pow_left r
        exact hcop_2r.dvd_of_dvd_mul_left h2r_d'q
    obtain ⟨s, rfl⟩ := h2r_q
    exact ⟨s, by rw [hq]; ring⟩
  · intro hrd
    obtain ⟨s, rfl⟩ := hrd
    refine ⟨?_, ⟨2 ^ r * s, by ring⟩⟩
    rw [hd', he_eq, pow_add]
    exact ⟨d' * s, by ring⟩

/-! ### Decomposition of `indicatorMod8` and Closure of Eisenstein Series under Twists -/

/-- Indicator function on `ZMod 8` detecting multiples of `2^e`. -/
def indDivPow (e : ℕ) : ZMod 8 → ℂ :=
  fun x ↦ if 2 ^ e ∣ x.val then 1 else 0

theorem indDivPow_natCast {e : ℕ} (he : e ≤ 3) (n : ℕ) :
    indDivPow e (n : ZMod 8) = if 2 ^ e ∣ n then 1 else 0 := by
  have h28 : 2 ^ e ∣ 8 := by
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> decide
  have hiff : 2 ^ e ∣ (n : ZMod 8).val ↔ 2 ^ e ∣ n := by
    rw [ZMod.val_natCast]
    exact Nat.dvd_mod_iff h28
  simp only [indDivPow, hiff]

/-- Function on `ZMod 8` given by `χ_{-4}(n / 2)` on even residues and `0` on odd residues. -/
noncomputable def indDiv2Chi4 : ZMod 8 → ℂ :=
  fun x ↦ if 2 ∣ x.val then chiNeg4 ((x.val / 2 : ℕ) : ZMod 4) else 0

theorem indDiv2Chi4_natCast (n : ℕ) :
    indDiv2Chi4 (n : ZMod 8) = if 2 ∣ n then chiNeg4 ((n / 2 : ℕ) : ZMod 4) else 0 := by
  simp only [indDiv2Chi4, ZMod.val_natCast]
  have hiff : 2 ∣ n % 8 ↔ 2 ∣ n := Nat.dvd_mod_iff (by decide : 2 ∣ 8)
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2]
    congr 1
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) h2), ite_eq_right_iff.mpr (absurd · h2)]

private lemma indDiv2Chi4_val (x : ZMod 8) :
    indDiv2Chi4 x = if x.val = 2 then 1 else if x.val = 6 then -1 else 0 := by
  have hlt : x.val < 8 := ZMod.val_lt x
  have hchi0 : chiNeg4 (0 : ZMod 4) = 0 := MulChar.map_nonunit _ (by decide)
  have hchi2 : chiNeg4 (2 : ZMod 4) = 0 := MulChar.map_nonunit _ (by decide)
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
      x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7) with
    h | h | h | h | h | h | h | h
  · simp [indDiv2Chi4, h, hchi0]
  · simp [indDiv2Chi4, h]
  · simp [indDiv2Chi4, h]
  · simp [indDiv2Chi4, h]
  · simp [indDiv2Chi4, h, hchi2]
  · simp [indDiv2Chi4, h]
  · simp [indDiv2Chi4, h, chiNeg4_three]
  · simp [indDiv2Chi4, h]

theorem indicatorMod8_decomp_even {r : ℕ} (hr : Even r) :
    (r % 8 = 0 ∧ indicatorMod8 r = indDivPow 3) ∨
    (r % 8 = 4 ∧ indicatorMod8 r = indDivPow 2 - indDivPow 3) ∨
    (r % 8 = 2 ∧ indicatorMod8 r = (1 / 2 : ℂ) • (indDivPow 1 - indDivPow 2 + indDiv2Chi4)) ∨
    (r % 8 = 6 ∧ indicatorMod8 r = (1 / 2 : ℂ) • (indDivPow 1 - indDivPow 2 - indDiv2Chi4)) := by
  obtain ⟨s, hs⟩ := hr
  have hmod : r % 8 = 0 ∨ r % 8 = 4 ∨ r % 8 = 2 ∨ r % 8 = 6 := by omega
  have hind : ∀ x : ZMod 8, indicatorMod8 r x = if x.val % 8 = r % 8 then 1 else 0 := fun x ↦ by
    have h := indicatorMod8_natCast r x.val
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have hcases : ∀ x : ZMod 8, x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
      x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := fun x ↦ by
    have := ZMod.val_lt x; omega
  rcases hmod with h | h | h | h
  · left; refine ⟨h, ?_⟩
    ext x; rw [hind, h, indDivPow]
    rcases hcases x with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv] <;> norm_num
  · right; left; refine ⟨h, ?_⟩
    ext x; rw [hind, h, Pi.sub_apply, indDivPow, indDivPow]
    rcases hcases x with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv] <;> norm_num
  · right; right; left; refine ⟨h, ?_⟩
    ext x
    rw [hind, h, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
      indDivPow, indDivPow, indDiv2Chi4_val]
    rcases hcases x with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv] <;> norm_num
  · right; right; right; refine ⟨h, ?_⟩
    ext x
    rw [hind, h, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.sub_apply,
      indDivPow, indDivPow, indDiv2Chi4_val]
    rcases hcases x with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv] <;> norm_num

theorem twist_indDivPow_paperEis_mem {N L u v w m t e : ℕ} [NeZero N] [NeZero L]
    [NeZero u] [NeZero v] [NeZero w] (hm : 2 ≤ m) (he : 1 ≤ e) (he3 : e ≤ 3)
    (hNL : N * 8 ∣ L) (hML : 8 * 8 ∣ L)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hε : ε.IsPrimitive) (hψ : ψ.IsPrimitive) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1)
    {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m)
    (htuv : t * (u * v) ∣ N) (htuvL : 16 * (t * (u * v)) ∣ L) :
    ModularForm.twist (indDivPow e) hNL hML
        (paperEis (N := N) m t hm ε ψ htuv (χ.generalizedBernoulli m)) ∈
      eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) := by
  have ht0 : t ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at htuv; exact NeZero.ne N (zero_dvd_iff.mp htuv)
  set j : ℕ := min e (t.factorization 2)
  set r : ℕ := e - j
  have hr3 : r ≤ 3 := by omega
  have h2r_dvd_8 : 2 ^ r ∣ 8 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;> rw [h] <;> decide
  have h1 : 2 ^ r * t * (u * v) ∣ L := by
    have : 2 ^ r * t * (u * v) ∣ 16 * (t * (u * v)) := by
      obtain ⟨q, hq⟩ := h2r_dvd_8.trans (by decide : 8 ∣ 16)
      exact ⟨q, by rw [hq]; ring⟩
    exact this.trans htuvL
  have h2_dvd : 2 * 2 ^ r * t * (u * v) ∣ L := by
    have : 2 * 2 ^ r * t * (u * v) ∣ 16 * (t * (u * v)) := by
      obtain ⟨q, hq⟩ := h2r_dvd_8
      exact ⟨q, by rw [show (16 : ℕ) = 2 * 8 by decide, hq]; ring⟩
    exact this.trans htuvL
  obtain ⟨c₁, c₂, hsum, hrec⟩ := sigmaTwisted_two_pow_mul_aux (k := m - 1) ε ψ r hr3
  have heq : ModularForm.twist (indDivPow e) hNL hML
        (paperEis (N := N) m t hm ε ψ htuv (χ.generalizedBernoulli m)) =
      c₁ • paperEis (N := L) m (2 ^ r * t) hm ε ψ h1 (χ.generalizedBernoulli m) +
        c₂ • paperEis (N := L) m (2 * 2 ^ r * t) hm ε ψ h2_dvd (χ.generalizedBernoulli m) := by
    refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
    rw [ModularForm.qExpansion_twist_coeff, indDivPow_natCast he3, qExpansion_add_coeff,
      qExpansion_smul_coeff, qExpansion_smul_coeff]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ite_eq_left (dvd_zero _), one_mul,
        qExpansion_paperEis_coeff_zero m t hm ε ψ htuv h2 hpar hψ hB hu1,
        qExpansion_paperEis_coeff_zero m (2 ^ r * t) hm ε ψ h1 h2 hpar hψ hB hu1,
        qExpansion_paperEis_coeff_zero m (2 * 2 ^ r * t) hm ε ψ h2_dvd h2 hpar hψ hB hu1]
      split_ifs with hu
      · subst hu
        have h1' : ε (2 : ZMod 1) = 1 := by rw [Subsingleton.elim (2 : ZMod 1) 1, map_one]
        simpa [← add_mul] using (hsum h1').symm
      · simp
    · rw [qExpansion_paperEis_coeff m t hm ε ψ htuv h2 hpar hψ _ hn,
        qExpansion_paperEis_coeff m (2 ^ r * t) hm ε ψ h1 h2 hpar hψ _ hn,
        qExpansion_paperEis_coeff m (2 * 2 ^ r * t) hm ε ψ h2_dvd h2 hpar hψ _ hn]
      have hdvd_iff : (2 ^ e ∣ n ∧ t ∣ n) ↔ 2 ^ r * t ∣ n := two_pow_and_dvd_iff ht0
      by_cases hrt : 2 ^ r * t ∣ n
      · obtain ⟨k, hk⟩ := hrt
        have hk0 : k ≠ 0 := fun h ↦ hn (by rw [hk, h, mul_zero])
        have hrt' : 2 ^ r * t ∣ n := ⟨k, hk⟩
        have ⟨h2e, ht_n⟩ := hdvd_iff.mpr hrt'
        have hnt : n / t = 2 ^ r * k := by
          rw [hk, show 2 ^ r * t * k = t * (2 ^ r * k) by ring,
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]
        have hnrt : n / (2 ^ r * t) = k := by
          rw [hk, Nat.mul_div_cancel_left _ (by positivity)]
        have h2rt_iff : 2 * 2 ^ r * t ∣ n ↔ 2 ∣ k := by
          rw [hk, show 2 * 2 ^ r * t = 2 ^ r * t * 2 by ring,
            Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ r * t)]
        have hn2rt : (if 2 * 2 ^ r * t ∣ n then sigmaTwisted (m - 1) ε ψ (n / (2 * 2 ^ r * t))
            else 0) = if 2 ∣ k then sigmaTwisted (m - 1) ε ψ (k / 2) else 0 := by
          by_cases h2k : 2 ∣ k
          · rw [ite_eq_left (h2rt_iff.mpr h2k), ite_eq_left h2k]
            congr 1; obtain ⟨s, rfl⟩ := h2k
            rw [hk, show 2 ^ r * t * (2 * s) = 2 * 2 ^ r * t * s by ring,
              Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by decide)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h2rt_iff.mp h) h2k),
              ite_eq_right_iff.mpr (absurd · h2k)]
        rw [ite_eq_left h2e, one_mul, ite_eq_left ht_n, ite_eq_left hrt', hnt, hnrt, hn2rt,
          hrec k hk0]
        ring
      · have hnot2 : ¬ 2 * 2 ^ r * t ∣ n := fun h ↦ hrt (dvd_trans ⟨2, by ring⟩ h)
        rw [ite_eq_right_iff.mpr (absurd · hrt), ite_eq_right_iff.mpr (absurd · hnot2)]
        by_cases h2e : 2 ^ e ∣ n
        · have ht_n : ¬ t ∣ n := fun ht' ↦ hrt (hdvd_iff.mp ⟨h2e, ht'⟩)
          rw [ite_eq_left h2e, ite_eq_right_iff.mpr (absurd · ht_n)]; ring
        · rw [ite_eq_right_iff.mpr (absurd · h2e)]; ring
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (paperEis_mem_eisensteinSubmodule hm hε hψ hpar h2 h1 _))
    (Submodule.smul_mem _ _ (paperEis_mem_eisensteinSubmodule hm hε hψ hpar h2 h2_dvd _))

theorem twist_indDivPow_correctedE2At_mem {N L d e : ℕ} [NeZero N] [NeZero L]
    (he : 1 ≤ e) (he3 : e ≤ 3) (hNL : N * 8 ∣ L) (hML : 8 * 8 ∣ L)
    (hd : d ∣ N) (hd16 : 16 * d ∣ L) :
    ModularForm.twist (indDivPow e) hNL hML (correctedE2At N d hd) ∈
      eisensteinSubmodule (k := 2) (le_refl 2) := by
  have hd0 : d ≠ 0 := fun h ↦ by rw [h] at hd; exact NeZero.ne N (zero_dvd_iff.mp hd)
  set j : ℕ := min e (d.factorization 2)
  set r : ℕ := e - j
  have hr3 : r ≤ 3 := by omega
  have h2e_dvd_8 : 2 ^ e ∣ 8 := by
    rcases (by omega : e = 1 ∨ e = 2 ∨ e = 3) with h | h | h <;> rw [h] <;> decide
  have h2r_dvd_8 : 2 ^ r ∣ 8 := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with h | h | h | h <;> rw [h] <;> decide
  have hD1 : 2 ^ e ∣ L := (h2e_dvd_8.trans (by decide : 8 ∣ 64)).trans hML
  have hD2 : 2 * 2 ^ e ∣ L := by
    obtain ⟨q, hq⟩ := h2e_dvd_8
    have h16 : 2 * 2 ^ e ∣ 16 := ⟨q, by rw [show (16 : ℕ) = 2 * 8 by decide, hq]; ring⟩
    exact h16.trans ((by decide : 16 ∣ 64).trans hML)
  have hDr1 : 2 ^ r * d ∣ L := by
    obtain ⟨q, hq⟩ := h2r_dvd_8.trans (by decide : 8 ∣ 16)
    have h16 : 2 ^ r * d ∣ 16 * d := ⟨q, by rw [hq]; ring⟩
    exact h16.trans hd16
  have hDr2 : 2 * 2 ^ r * d ∣ L := by
    obtain ⟨q, hq⟩ := h2r_dvd_8
    have h16 : 2 * 2 ^ r * d ∣ 16 * d := ⟨q, by rw [show (16 : ℕ) = 2 * 8 by decide, hq]; ring⟩
    exact h16.trans hd16
  set D : ℂ := (2 : ℂ) ^ e
  set D' : ℂ := (2 : ℂ) ^ r
  have hD_ne : D ≠ 0 := pow_ne_zero e two_ne_zero
  have hD'_ne : D' ≠ 0 := pow_ne_zero r two_ne_zero
  have heq : ModularForm.twist (indDivPow e) hNL hML (correctedE2At N d hd) =
      (-(2 * D - 1) / D) • correctedE2At L (2 ^ e) hD1 +
      ((2 * D - 2) / (2 * D)) • correctedE2At L (2 * 2 ^ e) hD2 +
      ((2 * D' - 1) / D') • correctedE2At L (2 ^ r * d) hDr1 +
      (-(2 * D' - 2) / (2 * D')) • correctedE2At L (2 * 2 ^ r * d) hDr2 := by
    refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
    rw [ModularForm.qExpansion_twist_coeff, indDivPow_natCast he3,
      qExpansion_add_coeff, qExpansion_add_coeff, qExpansion_add_coeff,
      qExpansion_smul_coeff, qExpansion_smul_coeff, qExpansion_smul_coeff, qExpansion_smul_coeff,
      qExpansion_correctedE2At_coeff, qExpansion_correctedE2At_coeff,
      qExpansion_correctedE2At_coeff, qExpansion_correctedE2At_coeff,
      qExpansion_correctedE2At_coeff]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [dvd_zero, ite_true, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hD_ne, hD'_ne]; ring
    · simp only [ite_eq_right_iff.mpr (absurd · hn)]
      have hterm1 : (if 2 ^ e ∣ n then (σ 1 n : ℂ) else 0) =
          (2 * D - 1) * (if 2 ^ e ∣ n then (σ 1 (n / 2 ^ e) : ℂ) else 0) -
            (2 * D - 2) * (if 2 * 2 ^ e ∣ n then (σ 1 (n / (2 * 2 ^ e)) : ℂ) else 0) := by
        by_cases h2e : 2 ^ e ∣ n
        · obtain ⟨k, hk⟩ := h2e
          have hk0 : k ≠ 0 := fun h ↦ hn (by rw [hk, h, mul_zero])
          have h2e' : 2 ^ e ∣ n := ⟨k, hk⟩
          have hq : n / 2 ^ e = k := by rw [hk, Nat.mul_div_cancel_left _ (by positivity)]
          have h2k_iff : 2 * 2 ^ e ∣ n ↔ 2 ∣ k := by
            rw [hk, show 2 * 2 ^ e = 2 ^ e * 2 by ring,
              Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ e)]
          have hq2 : (if 2 * 2 ^ e ∣ n then (σ 1 (n / (2 * 2 ^ e)) : ℂ) else 0) =
              if 2 ∣ k then (σ 1 (k / 2) : ℂ) else 0 := by
            by_cases h2k : 2 ∣ k
            · rw [ite_eq_left (h2k_iff.mpr h2k), ite_eq_left h2k]
              congr 1; obtain ⟨s, rfl⟩ := h2k
              rw [hk, show 2 ^ e * (2 * s) = 2 * 2 ^ e * s by ring,
                Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by decide)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h2k_iff.mp h) h2k),
                ite_eq_right_iff.mpr (absurd · h2k)]
          have hsig_eq : (σ 1 n : ℂ) =
              (2 * D - 1) * (σ 1 k : ℂ) -
                (2 * D - 2) * (if 2 ∣ k then (σ 1 (k / 2) : ℂ) else 0) := by
            rw [hk, sigma_one_two_pow_mul e he3 hk0]
          rw [ite_eq_left h2e', ite_eq_left h2e', hsig_eq, hq, hq2]
        · have hnot2 : ¬ 2 * 2 ^ e ∣ n := fun h ↦ h2e (dvd_trans ⟨2, by ring⟩ h)
          simp only [ite_eq_right_iff.mpr (absurd · h2e),
            ite_eq_right_iff.mpr (absurd · hnot2)]; ring
      have hdvd_iff : (2 ^ e ∣ n ∧ d ∣ n) ↔ 2 ^ r * d ∣ n := two_pow_and_dvd_iff hd0
      have hterm2 : (if 2 ^ e ∣ n then (if d ∣ n then (d : ℂ) * (σ 1 (n / d) : ℂ) else 0) else 0) =
          (d : ℂ) * ((2 * D' - 1) * (if 2 ^ r * d ∣ n then (σ 1 (n / (2 ^ r * d)) : ℂ) else 0) -
            (2 * D' - 2) *
              (if 2 * 2 ^ r * d ∣ n then (σ 1 (n / (2 * 2 ^ r * d)) : ℂ) else 0)) := by
        by_cases hrd : 2 ^ r * d ∣ n
        · obtain ⟨k, hk⟩ := hrd
          have hk0 : k ≠ 0 := fun h ↦ hn (by rw [hk, h, mul_zero])
          have hrd' : 2 ^ r * d ∣ n := ⟨k, hk⟩
          have ⟨h2e, hd_n⟩ := hdvd_iff.mpr hrd'
          have hnd : n / d = 2 ^ r * k := by
            rw [hk, show 2 ^ r * d * k = d * (2 ^ r * k) by ring,
              Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
          have hnrd : n / (2 ^ r * d) = k := by
            rw [hk, Nat.mul_div_cancel_left _ (by positivity)]
          have h2rd_iff : 2 * 2 ^ r * d ∣ n ↔ 2 ∣ k := by
            rw [hk, show 2 * 2 ^ r * d = 2 ^ r * d * 2 by ring,
              Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ r * d)]
          have hq2 : (if 2 * 2 ^ r * d ∣ n then (σ 1 (n / (2 * 2 ^ r * d)) : ℂ) else 0) =
              if 2 ∣ k then (σ 1 (k / 2) : ℂ) else 0 := by
            by_cases h2k : 2 ∣ k
            · rw [ite_eq_left (h2rd_iff.mpr h2k), ite_eq_left h2k]
              congr 1; obtain ⟨s, rfl⟩ := h2k
              rw [hk, show 2 ^ r * d * (2 * s) = 2 * 2 ^ r * d * s by ring,
                Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by decide)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h2rd_iff.mp h) h2k),
                ite_eq_right_iff.mpr (absurd · h2k)]
          simp only [ite_eq_left h2e, ite_eq_left hd_n, ite_eq_left hrd', hnd, hnrd, hq2,
            sigma_one_two_pow_mul r hr3 hk0, D']
        · have hnot2 : ¬ 2 * 2 ^ r * d ∣ n := fun h ↦ hrd (dvd_trans ⟨2, by ring⟩ h)
          rw [ite_eq_right_iff.mpr (absurd · hrd), ite_eq_right_iff.mpr (absurd · hnot2)]
          by_cases h2e : 2 ^ e ∣ n
          · have hd_n : ¬ d ∣ n := fun hd' ↦ hrd (hdvd_iff.mp ⟨h2e, hd'⟩)
            rw [ite_eq_left h2e, ite_eq_right_iff.mpr (absurd · hd_n)]; ring
          · rw [ite_eq_right_iff.mpr (absurd · h2e)]; ring
      have hlhs : (if 2 ^ e ∣ n then (1 : ℂ) else 0) *
            (-24 * ((σ 1 n : ℂ) - if d ∣ n then (d : ℂ) * (σ 1 (n / d) : ℂ) else 0)) =
          -24 * ((if 2 ^ e ∣ n then (σ 1 n : ℂ) else 0) -
            if 2 ^ e ∣ n then (if d ∣ n then (d : ℂ) * (σ 1 (n / d) : ℂ) else 0) else 0) := by
        split_ifs <;> ring
      rw [hlhs, hterm1, hterm2]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      set s1 : ℂ := if 2 ^ e ∣ n then (σ 1 (n / 2 ^ e) : ℂ) else 0
      set s2 : ℂ := if 2 * 2 ^ e ∣ n then (σ 1 (n / (2 * 2 ^ e)) : ℂ) else 0
      set s3 : ℂ := if 2 ^ r * d ∣ n then (σ 1 (n / (2 ^ r * d)) : ℂ) else 0
      set s4 : ℂ := if 2 * 2 ^ r * d ∣ n then (σ 1 (n / (2 * 2 ^ r * d)) : ℂ) else 0
      have hite1 : (if 2 ^ e ∣ n then D * (σ 1 (n / 2 ^ e) : ℂ) else 0) = D * s1 := by
        simp only [s1]; split_ifs <;> ring
      have hite2 : (if 2 * 2 ^ e ∣ n then 2 * D * (σ 1 (n / (2 * 2 ^ e)) : ℂ) else 0) =
          2 * D * s2 := by simp only [s2]; split_ifs <;> ring
      have hite3 : (if 2 ^ r * d ∣ n then D' * (d : ℂ) * (σ 1 (n / (2 ^ r * d)) : ℂ) else 0) =
          D' * (d : ℂ) * s3 := by simp only [s3]; split_ifs <;> ring
      have hite4 : (if 2 * 2 ^ r * d ∣ n then
          2 * D' * (d : ℂ) * (σ 1 (n / (2 * 2 ^ r * d)) : ℂ) else 0) =
          2 * D' * (d : ℂ) * s4 := by simp only [s4]; split_ifs <;> ring
      rw [hite1, hite2, hite3, hite4]
      field_simp [hD_ne, hD'_ne]
      ring
  rw [heq]
  repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
    exact correctedE2At_mem_eisensteinSubmodule L _ _)

private lemma chiNeg4_natCast_of_even {x : ℕ} (hx : 2 ∣ x) :
    chiNeg4 (x : ZMod 4) = 0 := by
  rw [← ZMod.natCast_mod x 4]
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 2) with h | h
  · rw [h]; exact MulChar.map_nonunit _ (by decide)
  · rw [h]; exact MulChar.map_nonunit _ (by decide)

theorem twist_indDiv2Chi4_paperEis_mem {N L u v u' v' w m t : ℕ} [NeZero N] [NeZero L]
    [NeZero u'] [NeZero v'] [NeZero w] (hm : 2 ≤ m)
    (hNL : N * 8 ∣ L) (hML : 8 * 8 ∣ L) (ht_odd : ¬ 2 ∣ t)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (ε' : DirichletCharacter ℂ u') (ψ' : DirichletCharacter ℂ v')
    (hε' : ε'.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ' : ψ'.IsPrimitive)
    (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (hpar' : ε' (-1) * ψ' (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) (h2' : m = 2 → ε' ≠ 1 ∨ ψ' ≠ 1)
    {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1' : u' = 1 → ψ'.generalizedBernoulli m = χ.generalizedBernoulli m)
    (hprod : ε' (2 : ZMod u') * ψ' (2 : ZMod v') = 0)
    (hodd_ε : ∀ x : ℕ, ¬ 2 ∣ x → ε (x : ZMod u) * chiNeg4 (x : ZMod 4) = ε' (x : ZMod u'))
    (hodd_ψ : ∀ x : ℕ, ¬ 2 ∣ x → ψ (x : ZMod v) * chiNeg4 (x : ZMod 4) = ψ' (x : ZMod v'))
    (htuv : t * (u * v) ∣ N) (h2L : 2 * t * (u' * v') ∣ L) (h4L : 4 * t * (u' * v') ∣ L) :
    ModularForm.twist indDiv2Chi4 hNL hML
        (paperEis (N := N) m t hm ε ψ htuv (χ.generalizedBernoulli m)) ∈
      eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) := by
  have ht0 : t ≠ 0 := fun h ↦ ht_odd (by rw [h]; exact dvd_zero 2)
  set A : ℂ := ε (2 : ZMod u) + ψ (2 : ZMod v) * (2 : ℂ) ^ (m - 1)
  set A' : ℂ := ε' (2 : ZMod u') + ψ' (2 : ZMod v') * (2 : ℂ) ^ (m - 1)
  set c : ℂ := chiNeg4 (t : ZMod 4) * A
  have heq : ModularForm.twist indDiv2Chi4 hNL hML
        (paperEis (N := N) m t hm ε ψ htuv (χ.generalizedBernoulli m)) =
      c • (paperEis (N := L) m (2 * t) hm ε' ψ' h2L (χ.generalizedBernoulli m) -
        A' • paperEis (N := L) m (4 * t) hm ε' ψ' h4L (χ.generalizedBernoulli m)) := by
    refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
    rw [ModularForm.qExpansion_twist_coeff, indDiv2Chi4_natCast,
      qExpansion_smul_coeff, qExpansion_sub_coeff, qExpansion_smul_coeff]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ite_eq_left (dvd_zero 2), Nat.zero_div, Nat.cast_zero,
        MulChar.map_nonunit _ (by decide : ¬ IsUnit (0 : ZMod 4)), zero_mul,
        qExpansion_paperEis_coeff_zero m (2 * t) hm ε' ψ' h2L h2' hpar' hψ' hB hu1',
        qExpansion_paperEis_coeff_zero m (4 * t) hm ε' ψ' h4L h2' hpar' hψ' hB hu1']
      split_ifs with hu'
      · subst hu'
        have h1' : ε' (2 : ZMod 1) = 1 := by rw [Subsingleton.elim (2 : ZMod 1) 1, map_one]
        have hψ2 : ψ' (2 : ZMod v') = 0 := by rw [h1', one_mul] at hprod; exact hprod
        have hA' : A' = 1 := by simp [A', h1', hψ2]
        rw [hA']; ring
      · ring
    · rw [qExpansion_paperEis_coeff m t hm ε ψ htuv h2 hpar hψ _ hn,
        qExpansion_paperEis_coeff m (2 * t) hm ε' ψ' h2L h2' hpar' hψ' _ hn,
        qExpansion_paperEis_coeff m (4 * t) hm ε' ψ' h4L h2' hpar' hψ' _ hn]
      have h2t_iff : (2 ∣ n ∧ t ∣ n) ↔ 2 * t ∣ n :=
        ⟨fun ⟨h2n, htn⟩ ↦
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ht_odd).mul_dvd_of_dvd_of_dvd h2n htn,
          fun h ↦ ⟨dvd_trans (dvd_mul_right 2 t) h, dvd_trans (dvd_mul_left t 2) h⟩⟩
      by_cases h2t : 2 * t ∣ n
      · obtain ⟨j, hj⟩ := h2t
        have hj0 : j ≠ 0 := fun h ↦ hn (by rw [hj, h, mul_zero])
        have h2t' : 2 * t ∣ n := ⟨j, hj⟩
        have ⟨h2n, htn⟩ := h2t_iff.mpr h2t'
        have hn2 : n / 2 = t * j := by
          rw [hj, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
        have hnt : n / t = 2 * j := by
          rw [hj, show 2 * t * j = t * (2 * j) by ring,
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]
        have hn2t : n / (2 * t) = j := by rw [hj, Nat.mul_div_cancel_left _ (by positivity)]
        have h4t_iff : 4 * t ∣ n ↔ 2 ∣ j := by
          rw [hj, show 4 * t = 2 * t * 2 by ring,
            Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 * t)]
        rw [ite_eq_left h2n, ite_eq_left htn, ite_eq_left h2t', hn2, hnt, hn2t, Nat.cast_mul,
          map_mul]
        by_cases h2j : 2 ∣ j
        · obtain ⟨s, rfl⟩ := h2j
          have hs0 : s ≠ 0 := fun h ↦ hj0 (by rw [h, mul_zero])
          have h4t : 4 * t ∣ n := h4t_iff.mpr (dvd_mul_right 2 s)
          have hn4t : n / (4 * t) = s := by
            rw [hj, show 2 * t * (2 * s) = 4 * t * s by ring,
              Nat.mul_div_cancel_left _ (by positivity)]
          rw [chiNeg4_natCast_of_even (dvd_mul_right 2 s), mul_zero, zero_mul,
            ite_eq_left h4t, hn4t, sigmaTwisted_two_mul ε' ψ' hs0]
          have hB' : ε' (2 : ZMod u') * ψ' (2 : ZMod v') * (2 : ℂ) ^ (m - 1) = 0 := by
            rw [hprod, zero_mul]
          rw [hB', zero_mul, sub_zero]
          simp only [A']; ring
        · have hnot4 : ¬ 4 * t ∣ n := fun h ↦ h2j (h4t_iff.mp h)
          rw [ite_eq_right_iff.mpr (absurd · hnot4), mul_zero, mul_zero, sub_zero,
            sigmaTwisted_two_mul ε ψ hj0, ite_eq_right_iff.mpr (absurd · h2j), mul_zero, sub_zero]
          have htwist_j : chiNeg4 (j : ZMod 4) * sigmaTwisted (m - 1) ε ψ j =
              sigmaTwisted (m - 1) ε' ψ' j := by
            rw [sigmaTwisted_def, sigmaTwisted_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hd_dvd : d ∣ j := Nat.dvd_of_mem_divisors hd
            have hd_odd : ¬ 2 ∣ d := fun h ↦ h2j (dvd_trans h hd_dvd)
            have hq_odd : ¬ 2 ∣ j / d := fun h ↦ h2j (dvd_trans h (Nat.div_dvd_of_dvd hd_dvd))
            have hmul_j : (j : ZMod 4) = ((j / d : ℕ) : ZMod 4) * (d : ZMod 4) := by
              rw [← Nat.cast_mul, Nat.div_mul_cancel hd_dvd]
            rw [hmul_j, map_mul]
            have h1 := hodd_ε (j / d) hq_odd
            have h2 := hodd_ψ d hd_odd
            calc
              chiNeg4 ((j / d : ℕ) : ZMod 4) * chiNeg4 (d : ZMod 4) *
                  (ε ((j / d : ℕ) : ZMod u) * ψ (d : ZMod v) * (d : ℂ) ^ (m - 1))
                  = (ε ((j / d : ℕ) : ZMod u) * chiNeg4 ((j / d : ℕ) : ZMod 4)) *
                      (ψ (d : ZMod v) * chiNeg4 (d : ZMod 4)) * (d : ℂ) ^ (m - 1) := by ring
              _ = ε' ((j / d : ℕ) : ZMod u') * ψ' (d : ZMod v') * (d : ℂ) ^ (m - 1) := by
                    rw [h1, h2]
          calc
            chiNeg4 (t : ZMod 4) * chiNeg4 (j : ZMod 4) *
                (-(2 * (m : ℂ) / χ.generalizedBernoulli m) * (A * sigmaTwisted (m - 1) ε ψ j))
                = c * (-(2 * (m : ℂ) / χ.generalizedBernoulli m) *
                    (chiNeg4 (j : ZMod 4) * sigmaTwisted (m - 1) ε ψ j)) := by simp only [c]; ring
            _ = c * (-(2 * (m : ℂ) / χ.generalizedBernoulli m) *
                    sigmaTwisted (m - 1) ε' ψ' j) := by rw [htwist_j]
      · have hnot4 : ¬ 4 * t ∣ n := fun h ↦ h2t (dvd_trans ⟨2, by ring⟩ h)
        rw [ite_eq_right_iff.mpr (absurd · h2t), ite_eq_right_iff.mpr (absurd · hnot4)]
        by_cases h2n : 2 ∣ n
        · have htn : ¬ t ∣ n := fun h ↦ h2t (h2t_iff.mp ⟨h2n, h⟩)
          rw [ite_eq_left h2n, ite_eq_right_iff.mpr (absurd · htn)]; ring
        · rw [ite_eq_right_iff.mpr (absurd · h2n)]; ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (paperEis_mem_eisensteinSubmodule hm hε' hψ' hpar' h2' h2L _)
    (Submodule.smul_mem _ _ (paperEis_mem_eisensteinSubmodule hm hε' hψ' hpar' h2' h4L _)))

/-! ### Restriction and `levelRaise 4` on `paperEis` and `correctedE2At` -/

theorem restrict_paperEis_eq {N N' u v m t : ℕ} [NeZero N] [NeZero N'] [NeZero v]
    (hm : 2 ≤ m) (hNN' : N ∣ N') (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (hψ : ψ.IsPrimitive) {w : ℕ} [NeZero w] {χ : DirichletCharacter ℂ w}
    (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m)
    (htuv : t * (u * v) ∣ N) :
    (paperEis (N := N) m t hm ε ψ htuv (χ.generalizedBernoulli m)).restrict
        (Gamma1_map_le_Gamma1_map_of_dvd hNN') =
      paperEis (N := N') m t hm ε ψ (htuv.trans hNN') (χ.generalizedBernoulli m) := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  rw [ModularForm.coe_restrict]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_paperEis_coeff_zero m t hm ε ψ htuv h2 hpar hψ hB hu1,
      qExpansion_paperEis_coeff_zero m t hm ε ψ (htuv.trans hNN') h2 hpar hψ hB hu1]
  · rw [qExpansion_paperEis_coeff m t hm ε ψ htuv h2 hpar hψ _ hn,
      qExpansion_paperEis_coeff m t hm ε ψ (htuv.trans hNN') h2 hpar hψ _ hn]

theorem levelRaise_four_paperEis_eq {N u v m t : ℕ} [NeZero N] [NeZero v]
    (hm : 2 ≤ m) (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (hψ : ψ.IsPrimitive) {w : ℕ} [NeZero w] {χ : DirichletCharacter ℂ w}
    (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m)
    (htuv : t * (u * v) ∣ N) :
    TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL N 4)
        (paperEis (N := N) m t hm ε ψ htuv (χ.generalizedBernoulli m)) =
      paperEis (N := 4 * N) m (4 * t) hm ε ψ
        (by obtain ⟨q, hq⟩ := htuv; exact ⟨q, by rw [hq]; ring⟩) (χ.generalizedBernoulli m) := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  rw [TauCeti.ModularForm.qExpansion_levelRaise_coeff_Gamma1]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left (dvd_zero 4), Nat.zero_div,
      qExpansion_paperEis_coeff_zero m t hm ε ψ htuv h2 hpar hψ hB hu1,
      qExpansion_paperEis_coeff_zero m (4 * t) hm ε ψ _ h2 hpar hψ hB hu1]
  · rw [qExpansion_paperEis_coeff m (4 * t) hm ε ψ _ h2 hpar hψ _ hn]
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      have hk0 : k ≠ 0 := fun h ↦ hn (by rw [h, mul_zero])
      rw [ite_eq_left (dvd_mul_right 4 k), Nat.mul_div_cancel_left _ (by decide),
        qExpansion_paperEis_coeff m t hm ε ψ htuv h2 hpar hψ _ hk0]
      have hiff : 4 * t ∣ 4 * k ↔ t ∣ k := Nat.mul_dvd_mul_iff_left (by decide)
      by_cases htk : t ∣ k
      · rw [ite_eq_left htk, ite_eq_left (hiff.mpr htk), Nat.mul_div_mul_left k t (by decide)]
      · rw [ite_eq_right_iff.mpr (absurd · htk),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) htk)]
    · have hnot : ¬ 4 * t ∣ n := fun h ↦ h4 (dvd_trans (dvd_mul_right 4 t) h)
      rw [ite_eq_right_iff.mpr (absurd · h4), ite_eq_right_iff.mpr (absurd · hnot), mul_zero]

theorem restrict_correctedE2At_eq {N N' d : ℕ} [NeZero N] [NeZero N'] (hNN' : N ∣ N')
    (hd : d ∣ N) :
    (correctedE2At N d hd).restrict (Gamma1_map_le_Gamma1_map_of_dvd hNN') =
      correctedE2At N' d (hd.trans hNN') := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  rw [ModularForm.coe_restrict, qExpansion_correctedE2At_coeff, qExpansion_correctedE2At_coeff]

theorem levelRaise_four_correctedE2At_eq {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL N 4)
        (correctedE2At N d hd) =
      (1 / 4 : ℂ) • (correctedE2At (4 * N) (4 * d)
          (by obtain ⟨q, hq⟩ := hd; exact ⟨q, by rw [hq]; ring⟩) -
        correctedE2At (4 * N) 4 (dvd_mul_right 4 N)) := by
  refine eq_of_qExpansion_coeff_eq fun n ↦ ?_
  simp only [TauCeti.ModularForm.qExpansion_levelRaise_coeff_Gamma1, qExpansion_smul_coeff,
    qExpansion_sub_coeff, qExpansion_correctedE2At_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp; ring
  · simp only [ite_eq_right_iff.mpr (absurd · hn)]
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      have hk0 : k ≠ 0 := fun h ↦ hn (by rw [h, mul_zero])
      rw [ite_eq_left (dvd_mul_right 4 k), Nat.mul_div_cancel_left _ (by decide),
        ite_eq_right_iff.mpr (absurd · hk0), ite_eq_left (dvd_mul_right 4 k)]
      have hiff : 4 * d ∣ 4 * k ↔ d ∣ k := Nat.mul_dvd_mul_iff_left (by decide)
      by_cases hdk : d ∣ k
      · rw [ite_eq_left hdk, ite_eq_left (hiff.mpr hdk), Nat.mul_div_mul_left k d (by decide)]
        push_cast; ring
      · rw [ite_eq_right_iff.mpr (absurd · hdk),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hdk)]
        push_cast; ring
    · have hnot : ¬ 4 * d ∣ n := fun h ↦ h4 (dvd_trans (dvd_mul_right 4 d) h)
      rw [ite_eq_right_iff.mpr (absurd · h4), ite_eq_right_iff.mpr (absurd · hnot),
        ite_eq_right_iff.mpr (absurd · h4)]
      ring

end Papers.arxiv_2107_00787
