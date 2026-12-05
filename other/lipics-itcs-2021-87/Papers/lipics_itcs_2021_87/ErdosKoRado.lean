module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper
   copyright (c) the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2021_87.ClassicalMeasures

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# Erdős–Ko–Rado Stability for Low-Degree Families on `S_n`

This file proves Theorem 5 of "Complexity Measures on the Symmetric Group and Beyond":

* **Theorem 5** (`theorem_5_t_intersecting_low_degree`): For every `d, t : ℕ`, there exist
  explicit constants `N₀, C > 0` such that for all `n ≥ N₀`, every `t`-intersecting family
  `F ⊆ S_n` whose characteristic function has degree at most `d` and which is not contained in
  any `t`-star satisfies `|F| ≤ C * (n - t - 1)!`.
* **Uniqueness corollary** (`theorem_5_t_star_of_card_eq_factorial`): If in addition
  `|F| = (n - t)!` and `n > max N₀ (C + t)`, then `F` is a `t`-star.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-- A family `F ⊆ S_n` is `t`-intersecting if every two permutations in `F` agree on at
least `t` indices. -/
@[expose] def IsPermTIntersecting {n : ℕ} (t : ℕ)
    (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ π ∈ F, ∀ σ ∈ F, t ≤ (Finset.univ.filter fun i : Fin n ↦ π i = σ i).card

/-- A family `F ⊆ S_n` is contained in a `t`-star if there exist `t` indices on which all
permutations in `F` take the same values. -/
@[expose] def IsContainedInPermTStar {n : ℕ} (t : ℕ)
    (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∃ (I : Finset (Fin n)) (π₀ : Equiv.Perm (Fin n)),
    I.card = t ∧ ∀ π ∈ F, ∀ i ∈ I, π i = π₀ i

/-- A family `F ⊆ S_n` is a `t`-star if it consists of all permutations taking prescribed values
on a set `I` of `t` indices. -/
@[expose] def IsPermTStar {n : ℕ} (t : ℕ)
    (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∃ (I : Finset (Fin n)) (π₀ : Equiv.Perm (Fin n)),
    I.card = t ∧ F = Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ I, π i = π₀ i

/-- The number of permutations in `S_n` agreeing with `π₀` on a subset `I` of `Fin n` is
`(n - |I|)!`. -/
theorem card_filter_agree_on {n : ℕ} (I : Finset (Fin n)) (π₀ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ I, π i = π₀ i).card =
      Nat.factorial (n - I.card) := by
  classical
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ I, π i = π₀ i
  let e : S ≃ Equiv.Perm {i : Fin n // i ∉ I} := {
    toFun := fun ⟨π, hπ⟩ ↦
      (π₀⁻¹ * π).subtypePerm fun i ↦ by
        simp only [Equiv.Perm.mul_apply]
        constructor
        · intro hi hmem
          have h1 : π i = π₀ i := (mem_filter.mp hπ).2 i hmem
          have h2 : π₀⁻¹ (π i) = i := by rw [h1]; exact Equiv.symm_apply_apply π₀ i
          exact hi (h2.symm ▸ hmem)
        · intro hi hmem
          have h1 : π₀ ((π₀⁻¹ * π) i) = π i := by simp [Equiv.Perm.mul_apply]
          have h2 : π ((π₀⁻¹ * π) i) = π₀ ((π₀⁻¹ * π) i) := (mem_filter.mp hπ).2 _ hmem
          have h3 : (π₀⁻¹ * π) i = i := π.injective (h2.trans h1)
          exact hi (h3 ▸ hmem)
    invFun := fun τ ↦
      ⟨π₀ * Equiv.Perm.ofSubtype τ, mem_filter.mpr ⟨mem_univ _, fun i hi ↦ by
        simp [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hi)]⟩⟩
    left_inv := fun ⟨π, hπ⟩ ↦ by
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      let τ : Equiv.Perm {x : Fin n // x ∉ I} := (π₀⁻¹ * π).subtypePerm fun j ↦ by
        simp only [Equiv.Perm.mul_apply]
        constructor
        · intro hj hmem
          have h1 : π j = π₀ j := (mem_filter.mp hπ).2 j hmem
          have h2 : π₀⁻¹ (π j) = j := by rw [h1]; exact Equiv.symm_apply_apply π₀ j
          exact hj (h2.symm ▸ hmem)
        · intro hj hmem
          have h1 : π₀ ((π₀⁻¹ * π) j) = π j := by simp [Equiv.Perm.mul_apply]
          have h2 : π ((π₀⁻¹ * π) j) = π₀ ((π₀⁻¹ * π) j) := (mem_filter.mp hπ).2 _ hmem
          have h3 : (π₀⁻¹ * π) j = j := π.injective (h2.trans h1)
          exact hj (h3 ▸ hmem)
      change (π₀ * Equiv.Perm.ofSubtype τ) i = π i
      simp only [Equiv.Perm.mul_apply]
      by_cases hi : i ∈ I
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hi)]
        exact ((mem_filter.mp hπ).2 i hi).symm
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hi]
        simp [τ, Equiv.Perm.mul_apply]
    right_inv := fun τ ↦ by
      refine Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext ?_
      simp
  }
  have h1 : Fintype.card S = Fintype.card (Equiv.Perm {i : Fin n // i ∉ I}) :=
    Fintype.card_congr e
  have h2 : Fintype.card {i : Fin n // i ∉ I} = n - I.card := by
    have hcomp : Fintype.card {i : Fin n // i ∉ I} = Iᶜ.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
  rw [Fintype.card_coe, Fintype.card_perm, h2] at h1
  exact h1

/-- Given two subsets `R, T ⊆ Fin n` of the same cardinality `≥ 2` and a permutation `π`,
there exists a bijection `g : R ≃ T` such that `g x ≠ π x` for every `x ∈ R`. -/
private theorem exists_bijection_avoiding {n : ℕ} (R T : Finset (Fin n)) (hcard : R.card = T.card)
    (hge : 2 ≤ R.card) (π : Equiv.Perm (Fin n)) :
    ∃ g : R ≃ T, ∀ x : R, (g x : Fin n) ≠ π x.1 := by
  classical
  let A : Finset (Fin n) := R.filter fun x ↦ π x ∈ T
  have hAsub : A ⊆ R := Finset.filter_subset _ _
  have hAimg : A.image π ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  by_cases hA0 : A.card = 0
  · let g : R ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
    refine ⟨g, fun x heq ↦ ?_⟩
    have hxA : x.1 ∈ A := mem_filter.mpr ⟨x.2, heq ▸ (g x).2⟩
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x.1, hxA⟩
    omega
  · by_cases hA1 : A.card = 1
    · obtain ⟨x₀, hx₀A⟩ := Finset.card_eq_one.mp hA1
      have hx₀mem : x₀ ∈ A := hx₀A ▸ mem_singleton_self x₀
      have hx₀R : x₀ ∈ R := hAsub hx₀mem
      have hπx₀T : π x₀ ∈ T := (mem_filter.mp hx₀mem).2
      have hTge : 2 ≤ T.card := hcard ▸ hge
      have hne_rem : (T.erase (π x₀)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hπx₀T]
        omega
      obtain ⟨y₀, hy₀⟩ := hne_rem
      obtain ⟨hy₀ne, hy₀T⟩ := mem_erase.mp hy₀
      have hrem_card : (R.erase x₀).card = (T.erase y₀).card := by
        rw [Finset.card_erase_of_mem hx₀R, Finset.card_erase_of_mem hy₀T, hcard]
      let gRem : (R.erase x₀ : Finset (Fin n)) ≃ (T.erase y₀ : Finset (Fin n)) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hrem_card])
      let toF : R → T := fun x ↦
        if hx : x.1 = x₀ then ⟨y₀, hy₀T⟩
        else ⟨(gRem ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).1,
          (mem_erase.mp (gRem ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).2).2⟩
      have hInj : Function.Injective toF := by
        intro a b hab
        simp only [toF] at hab
        by_cases ha : a.1 = x₀ <;> by_cases hb : b.1 = x₀
        · exact Subtype.ext (ha.trans hb.symm)
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          exact absurd hab.symm (mem_erase.mp (gRem ⟨b.1, mem_erase.mpr ⟨hb, b.2⟩⟩).2).1
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          exact absurd hab (mem_erase.mp (gRem ⟨a.1, mem_erase.mpr ⟨ha, a.2⟩⟩).2).1
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          exact Subtype.ext (congrArg (fun x : ↥(R.erase x₀) ↦ x.1)
            (gRem.injective (Subtype.ext hab)))
      have hBij : Function.Bijective toF :=
        (Fintype.bijective_iff_injective_and_card toF).mpr
          ⟨hInj, by rw [Fintype.card_coe, Fintype.card_coe, hcard]⟩
      refine ⟨Equiv.ofBijective toF hBij, fun x ↦ ?_⟩
      simp only [Equiv.ofBijective_apply, toF]
      by_cases hx : x.1 = x₀
      · simp only [hx, ↓reduceDIte]
        exact hy₀ne
      · simp only [hx, ↓reduceDIte]
        intro heq
        have hxA : x.1 ∈ A := mem_filter.mpr ⟨x.2, heq ▸
          (mem_erase.mp (gRem ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).2).2⟩
        rw [hx₀A, mem_singleton] at hxA
        exact hx hxA
    · have hAge2 : 2 ≤ A.card := by omega
      let k := A.card
      let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let shift (j : Fin k) : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hshift_ne : ∀ j : Fin k, shift j ≠ j := by
        intro j heq
        have hval := congrArg Fin.val heq
        simp only [shift] at hval
        by_cases hlast : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have hj : j.val + 1 = k := by omega
          rw [hj, Nat.mod_self] at hval; omega
      have hshift_inj : Function.Injective shift := by
        intro a b hab
        have hval := congrArg Fin.val hab
        simp only [shift] at hval
        by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
          exact Fin.ext (by omega)
        · have hb' : b.val + 1 = k := by omega
          rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval
          omega
        · have ha' : a.val + 1 = k := by omega
          rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval
          omega
        · have ha' : a.val + 1 = k := by omega
          have hb' : b.val + 1 = k := by omega
          exact Fin.ext (by omega)
      have hrem_card : (R \ A).card = (T \ A.image π).card := by
        rw [Finset.card_sdiff_of_subset hAsub, Finset.card_sdiff_of_subset hAimg,
          Finset.card_image_of_injective _ π.injective, hcard]
      let gRem : (R \ A : Finset (Fin n)) ≃ (T \ A.image π : Finset (Fin n)) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hrem_card])
      let toF : R → T := fun x ↦
        if hxA : x.1 ∈ A then
          ⟨π (eA (shift (eA.symm ⟨x.1, hxA⟩))).1,
            hAimg (mem_image_of_mem π (eA (shift (eA.symm ⟨x.1, hxA⟩))).2)⟩
        else
          ⟨(gRem ⟨x.1, mem_sdiff.mpr ⟨x.2, hxA⟩⟩).1,
            (mem_sdiff.mp (gRem ⟨x.1, mem_sdiff.mpr ⟨x.2, hxA⟩⟩).2).1⟩
      have hInj : Function.Injective toF := by
        intro a b hab
        simp only [toF] at hab
        by_cases ha : a.1 ∈ A <;> by_cases hb : b.1 ∈ A
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          have h1 := π.injective hab
          have h2 := eA.injective (Subtype.ext h1)
          have h3 := hshift_inj h2
          exact Subtype.ext (congrArg (Subtype.val : A → Fin n) (eA.symm.injective h3))
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          have hmem := (mem_sdiff.mp (gRem ⟨b.1, mem_sdiff.mpr ⟨b.2, hb⟩⟩).2).2
          exact absurd (hab ▸ mem_image_of_mem π (eA (shift (eA.symm ⟨a.1, ha⟩))).2) hmem
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          have hmem := (mem_sdiff.mp (gRem ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩).2).2
          exact absurd (hab.symm ▸ mem_image_of_mem π (eA (shift (eA.symm ⟨b.1, hb⟩))).2) hmem
        · simp only [ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
          exact Subtype.ext (congrArg (fun x : ↥(R \ A) ↦ x.1)
            (gRem.injective (Subtype.ext hab)))
      have hBij : Function.Bijective toF :=
        (Fintype.bijective_iff_injective_and_card toF).mpr
          ⟨hInj, by rw [Fintype.card_coe, Fintype.card_coe, hcard]⟩
      refine ⟨Equiv.ofBijective toF hBij, fun x ↦ ?_⟩
      simp only [Equiv.ofBijective_apply, toF]
      by_cases hx : x.1 ∈ A
      · simp only [hx, ↓reduceDIte]
        intro heq
        have h1 := π.injective heq
        have h2 : eA (shift (eA.symm ⟨x.1, hx⟩)) = ⟨x.1, hx⟩ := Subtype.ext h1
        have h3 := congrArg eA.symm h2
        simp only [Equiv.symm_apply_apply] at h3
        exact hshift_ne _ h3
      · simp only [hx, ↓reduceDIte]
        intro heq
        have hxA : x.1 ∈ A := mem_filter.mpr ⟨x.2, heq ▸
          (mem_sdiff.mp (gRem ⟨x.1, mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).1⟩
        exact hx hxA

/-- **Cyclic-shift certificate intersection lemma**: if `F ⊆ S_n` is `t`-intersecting,
`p` is a 1-certificate of `F` at `π₀ ∈ F`, and `|p| + 2 ≤ n`, then every `π ∈ F` agrees
with `π₀` on at least `t` indices inside `p`. -/
theorem card_agree_on_certificate_ge {n t : ℕ} {F : Finset (Equiv.Perm (Fin n))}
    (hinter : IsPermTIntersecting t F) {π₀ : Equiv.Perm (Fin n)} (hπ₀ : π₀ ∈ F)
    {p : Finset (Fin n)} (hp : IsPermCertificate (fun π ↦ decide (π ∈ F)) π₀ p)
    (hn : p.card + 2 ≤ n) :
    ∀ π ∈ F, t ≤ (p.filter fun i ↦ π i = π₀ i).card := by
  classical
  intro π hπ
  let R : Finset (Fin n) := pᶜ
  let T : Finset (Fin n) := (p.image π₀)ᶜ
  have hcardRT : R.card = T.card := by
    simp [R, T, Finset.card_compl, Finset.card_image_of_injective _ π₀.injective]
  have hRge : 2 ≤ R.card := by
    simp only [R, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨g, hg⟩ := exists_bijection_avoiding R T hcardRT hRge π
  let σFun : Fin n → Fin n := fun i ↦
    if hi : i ∈ p then π₀ i else (g ⟨i, mem_compl.mpr hi⟩).1
  have hσInj : Function.Injective σFun := by
    intro a b hab
    simp only [σFun] at hab
    by_cases ha : a ∈ p <;> by_cases hb : b ∈ p
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact π₀.injective hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hnot := mem_compl.mp (g ⟨b, mem_compl.mpr hb⟩).2
      exact absurd (hab ▸ mem_image_of_mem π₀ ha) hnot
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hnot := mem_compl.mp (g ⟨a, mem_compl.mpr ha⟩).2
      exact absurd (hab.symm ▸ mem_image_of_mem π₀ hb) hnot
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (g.injective (Subtype.ext hab))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σFun ((Finite.injective_iff_bijective).mp hσInj)
  have hσ_on : ∀ i ∈ p, σ i = π₀ i := fun i hi ↦ by simp [σ, σFun, hi]
  have hσ_mem : σ ∈ F := by
    have heq := hp σ hσ_on
    simpa [hπ₀] using heq
  have hsub : (Finset.univ.filter fun i : Fin n ↦ π i = σ i) ⊆
      (p.filter fun i ↦ π i = π₀ i) := by
    intro i hi
    have hπσ : π i = σ i := (mem_filter.mp hi).2
    by_cases hip : i ∈ p
    · exact mem_filter.mpr ⟨hip, hπσ.trans (hσ_on i hip)⟩
    · have hσi : σ i = (g ⟨i, mem_compl.mpr hip⟩).1 := by simp [σ, σFun, hip]
      exact absurd (hσi.symm.trans hπσ.symm) (hg ⟨i, mem_compl.mpr hip⟩)
  exact (hinter π hπ σ hσ_mem).trans (Finset.card_le_card hsub)

/-- **Theorem 5**: For every `d, t : ℕ`, there exist `N₀, C > 0` such that for every `n ≥ N₀`,
if `F ⊆ S_n` is `t`-intersecting, its characteristic function has degree at most `d`, and `F`
is not contained in any `t`-star, then `|F| ≤ C * (n - t - 1)!`. -/
theorem theorem_5_t_intersecting_low_degree (d t : ℕ) :
    ∃ N₀ C : ℕ, 0 < N₀ ∧ 0 < C ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ F : Finset (Equiv.Perm (Fin n)),
        IsPermTIntersecting t F →
        permDegree (fun π ↦ decide (π ∈ F)) ≤ d →
        ¬IsContainedInPermTStar t F →
        F.card ≤ C * Nat.factorial (n - t - 1) := by
  classical
  let K : ℕ := 12 * d ^ 4
  let N₀ : ℕ := max (K + 2) (t + 1)
  let C : ℕ := max 1 (Nat.choose K t * K)
  refine ⟨N₀, C, by omega, by omega, fun n hn F hinter hdeg hnotStar ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨π₀, hπ₀⟩
  · simp
  have hcert_bound : permCertificateComplexity (fun π ↦ decide (π ∈ F)) ≤ K := by
    have h1 := permCertificateComplexity_le_twelve_mul_permDegree_pow_four
      (fun π ↦ decide (π ∈ F))
    exact h1.trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hdeg 4))
  obtain ⟨p₀, hp₀cert, hp₀card_at⟩ := exists_isPermCertificate_at (fun π ↦ decide (π ∈ F)) π₀
  have hp₀card : p₀.card ≤ K :=
    hp₀card_at.trans ((Finset.le_sup (f := permCertificateComplexityAt _) (mem_univ π₀)).trans
      hcert_bound)
  -- Every `π ∈ F` agrees with `π₀` on some `t`-subset `q ⊆ p₀`
  let Qset : Finset (Finset (Fin n)) := p₀.powersetCard t
  have hcover : F ⊆ Qset.biUnion fun q ↦ F.filter fun π ↦ ∀ i ∈ q, π i = π₀ i := by
    intro π hπ
    have hagree : t ≤ (p₀.filter fun i ↦ π i = π₀ i).card :=
      card_agree_on_certificate_ge hinter hπ₀ hp₀cert (by omega) π hπ
    obtain ⟨q, hqsub, hqcard⟩ := Finset.exists_subset_card_eq hagree
    refine mem_biUnion.mpr ⟨q, mem_powersetCard.mpr ⟨hqsub.trans (Finset.filter_subset _ _),
      hqcard⟩, mem_filter.mpr ⟨hπ, fun i hi ↦ (mem_filter.mp (hqsub hi)).2⟩⟩
  -- For each `t`-subset `q ∈ Qset`, `F_q = {π ∈ F | ∀ i ∈ q, π i = π₀ i}` has size
  -- at most `K * (n - t - 1)!`
  have hFq_bound : ∀ q ∈ Qset,
      (F.filter fun π ↦ ∀ i ∈ q, π i = π₀ i).card ≤ K * Nat.factorial (n - t - 1) := by
    intro q hq
    obtain ⟨hqsub, hqcard⟩ := mem_powersetCard.mp hq
    -- Since `F` is not contained in a `t`-star, some `π_q ∈ F` disagrees with `π₀` on `q`
    have hex : ∃ πq ∈ F, ¬∀ i ∈ q, πq i = π₀ i := by
      by_contra hall
      push Not at hall
      exact hnotStar ⟨q, π₀, hqcard, hall⟩
    obtain ⟨πq, hπq, hπq_ne⟩ := hex
    obtain ⟨pq, hpqcert, hpqcard_at⟩ := exists_isPermCertificate_at (fun π ↦ decide (π ∈ F)) πq
    have hpqcard : pq.card ≤ K :=
      hpqcard_at.trans ((Finset.le_sup (f := permCertificateComplexityAt _) (mem_univ πq)).trans
        hcert_bound)
    -- Every `π ∈ F_q` agrees with `πq` on at least `t = q.card` indices in `pq`, and disagrees
    -- with `πq` on some `i₀ ∈ q` (since `π` agrees with `π₀` on `q` whereas `πq` does not).
    -- Hence `{j ∈ pq | π j = πq j}` cannot be contained in `q`, so there exists `j ∈ pq \ q`
    -- with `π j = πq j`.
    have hcover_q : (F.filter fun π ↦ ∀ i ∈ q, π i = π₀ i) ⊆
        (pq \ q).biUnion fun j ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (∀ i ∈ q, π i = π₀ i) ∧ π j = πq j := by
      intro π hπf
      obtain ⟨hπF, hπq_agree⟩ := mem_filter.mp hπf
      have hagree_pq : t ≤ (pq.filter fun j ↦ π j = πq j).card :=
        card_agree_on_certificate_ge hinter hπq hpqcert (by omega) π hπF
      push Not at hπq_ne
      obtain ⟨i₀, hi₀q, hi₀ne⟩ := hπq_ne
      have hex_j : ∃ j ∈ pq \ q, π j = πq j := by
        by_contra hnone
        push Not at hnone
        have hsub_erase : (pq.filter fun j ↦ π j = πq j) ⊆ q.erase i₀ := by
          intro j hj
          obtain ⟨hjpq, hjEq⟩ := mem_filter.mp hj
          have hjq : j ∈ q := by
            by_contra hnjq
            exact hnone j (mem_sdiff.mpr ⟨hjpq, hnjq⟩) hjEq
          have hjne : j ≠ i₀ := by
            intro heq
            subst heq
            exact hi₀ne (hjEq.symm.trans (hπq_agree j hi₀q))
          exact mem_erase.mpr ⟨hjne, hjq⟩
        have hle := Finset.card_le_card hsub_erase
        rw [Finset.card_erase_of_mem hi₀q, hqcard] at hle
        have htpos : 0 < t := by
          rw [← hqcard]
          exact Finset.card_pos.mpr ⟨i₀, hi₀q⟩
        omega
      obtain ⟨j, hj, hjEq⟩ := hex_j
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ π, hπq_agree, hjEq⟩⟩
    have hcard_branch : ∀ j ∈ pq \ q,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (∀ i ∈ q, π i = π₀ i) ∧ π j = πq j).card ≤ Nat.factorial (n - t - 1) := by
      intro j hj
      by_cases hne : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (∀ i ∈ q, π i = π₀ i) ∧ π j = πq j).Nonempty
      · obtain ⟨π₁, hπ₁⟩ := hne
        obtain ⟨hπ₁q, hπ₁j⟩ := (mem_filter.mp hπ₁).2
        have hsub1 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (∀ i ∈ q, π i = π₀ i) ∧ π j = πq j) ⊆
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
              ∀ i ∈ insert j q, π i = π₁ i) := by
          intro π hπ
          obtain ⟨hπq', hπj'⟩ := (mem_filter.mp hπ).2
          refine mem_filter.mpr ⟨mem_univ π, fun i hi ↦ ?_⟩
          rcases mem_insert.mp hi with rfl | hiq
          · exact hπj'.trans hπ₁j.symm
          · exact (hπq' i hiq).trans (hπ₁q i hiq).symm
        have hcard1 := (Finset.card_le_card hsub1).trans_eq (card_filter_agree_on (insert j q) π₁)
        have hjnot : j ∉ q := (mem_sdiff.mp hj).2
        rw [Finset.card_insert_of_notMem hjnot, hqcard] at hcard1
        have hsub_eq : n - (t + 1) = n - t - 1 := by omega
        rw [hsub_eq] at hcard1
        exact hcard1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    calc (F.filter fun π ↦ ∀ i ∈ q, π i = π₀ i).card
        ≤ ∑ j ∈ pq \ q, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            (∀ i ∈ q, π i = π₀ i) ∧ π j = πq j).card :=
          (Finset.card_le_card hcover_q).trans Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ pq \ q, Nat.factorial (n - t - 1) := Finset.sum_le_sum hcard_branch
      _ = (pq \ q).card * Nat.factorial (n - t - 1) := by simp
      _ ≤ K * Nat.factorial (n - t - 1) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hpqcard)
  have hQcard : Qset.card ≤ Nat.choose K t := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose t hp₀card
  calc F.card
      ≤ ∑ q ∈ Qset, (F.filter fun π ↦ ∀ i ∈ q, π i = π₀ i).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Qset, K * Nat.factorial (n - t - 1) := Finset.sum_le_sum hFq_bound
    _ = Qset.card * (K * Nat.factorial (n - t - 1)) := by simp
    _ ≤ Nat.choose K t * (K * Nat.factorial (n - t - 1)) :=
        Nat.mul_le_mul_right _ hQcard
    _ = (Nat.choose K t * K) * Nat.factorial (n - t - 1) := by ring
    _ ≤ C * Nat.factorial (n - t - 1) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)

/-- **Theorem 5 (uniqueness corollary)**: For every `d, t : ℕ`, there exists `N₁ > 0` such that
for every `n ≥ N₁`, if `F ⊆ S_n` is `t`-intersecting, has characteristic function of degree at
most `d`, and satisfies `|F| = (n - t)!`, then `F` is a `t`-star. -/
theorem theorem_5_t_star_of_card_eq_factorial (d t : ℕ) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (n : ℕ), N₁ ≤ n →
      ∀ F : Finset (Equiv.Perm (Fin n)),
        IsPermTIntersecting t F →
        permDegree (fun π ↦ decide (π ∈ F)) ≤ d →
        F.card = Nat.factorial (n - t) →
        IsPermTStar t F := by
  classical
  obtain ⟨N₀, C, hN₀, hC, hthm5⟩ := theorem_5_t_intersecting_low_degree d t
  refine ⟨max N₀ (C + t + 1), by omega, fun n hn F hinter hdeg hcard ↦ ?_⟩
  have hcontained : IsContainedInPermTStar t F := by
    by_contra hnot
    have hle := hthm5 n (le_trans (le_max_left _ _) hn) F hinter hdeg hnot
    have hsub : n - t = (n - t - 1) + 1 := by omega
    have hfac : Nat.factorial (n - t) = (n - t - 1 + 1) * Nat.factorial (n - t - 1) := by
      conv_lhs => rw [hsub]
      exact Nat.factorial_succ (n - t - 1)
    rw [hcard, hfac] at hle
    have hpos : 0 < Nat.factorial (n - t - 1) := Nat.factorial_pos _
    have hgt : C < n - t - 1 + 1 := by omega
    have hstrict : C * Nat.factorial (n - t - 1) < (n - t - 1 + 1) * Nat.factorial (n - t - 1) :=
      Nat.mul_lt_mul_of_pos_right hgt hpos
    omega
  obtain ⟨I, π₀, hIcard, hFsub⟩ := hcontained
  refine ⟨I, π₀, hIcard, ?_⟩
  let star : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ I, π i = π₀ i
  have hsub : F ⊆ star := fun π hπ ↦ mem_filter.mpr ⟨mem_univ π, hFsub π hπ⟩
  have hstar_card : star.card = Nat.factorial (n - t) := by
    rw [card_filter_agree_on, hIcard]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hstar_card, hcard])

end Papers.lipics_itcs_2021_87
