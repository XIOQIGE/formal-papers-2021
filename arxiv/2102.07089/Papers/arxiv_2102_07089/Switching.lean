module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Permutation Switching Lemmas and Hard Graph Family for `2Δ`-Coloring

This module supplies the combinatorial ingredients for our self-contained proof of the
`Ω(n √n)` Monte Carlo lower bound (Assadi–Chen–Khanna, SODA 2019, Lemma 5.6) and Corollary 1
of Morris–Song (`arXiv:2102.07089`).

## Main definitions

* `Papers.arxiv_2102_07089.validPerms`: permutations matching forced pairs `D` and avoiding
  forbidden pairs `N`.
* `Papers.arxiv_2102_07089.HardInst`, `Papers.arxiv_2102_07089.hardGraph`, and
  `Papers.arxiv_2102_07089.hardOracle`: the `3`-part disjoint-clique plus `3` independent
  random cross-part bijections graph family of exact maximum degree `Δ = d + 2`.

## Main results

* `Papers.arxiv_2102_07089.card_validPerms_pair_hit_le`: `2`-switching upper bound on the
  fraction of valid permutations hitting an unqueried pair `(u, v)`.
* `Papers.arxiv_2102_07089.card_validPerms_avoid_le`: `2`-switching upper bound on the
  fraction of valid permutations avoiding a large monochromatic pair set `M`.
* `Papers.arxiv_2102_07089.card_slot_hit_le`: `2`-switching upper bound on the fraction of
  slot permutations placing a hidden neighbor at an unqueried slot `j`.
* `Papers.arxiv_2102_07089.crossMonoPairs_sum_ge`: Cauchy–Schwarz lower bound showing every
  `2Δ`-coloring valid on the base cliques leaves `≥ 3/4 · m (Δ - 3)` cross-part monochromatic
  pairs.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset

/-! ### Generic `2`-Switching Lemmas on `Equiv.Perm` -/

/-- The finset of permutations of `α` matching every forced pair `(x, y) ∈ D` and avoiding
every forbidden pair `(x, y) ∈ N`. -/
def validPerms {α : Type*} [Fintype α] [DecidableEq α]
    (D N : Finset (α × α)) : Finset (Equiv.Perm α) :=
  univ.filter fun σ => (∀ p ∈ D, σ p.1 = p.2) ∧ (∀ p ∈ N, σ p.1 ≠ p.2)

/-- Membership characterization for `validPerms`. -/
theorem mem_validPerms {α : Type*} [Fintype α] [DecidableEq α]
    {D N : Finset (α × α)} {σ : Equiv.Perm α} :
    σ ∈ validPerms D N ↔ (∀ p ∈ D, σ p.1 = p.2) ∧ (∀ p ∈ N, σ p.1 ≠ p.2) := by
  simp [validPerms]

/-- **Online pair-query switching lemma**: if `u` and `v` are unmatched in `D`, then the
fraction of `σ ∈ validPerms D N` with `σ u = v` satisfies
`(m - |D| - 1 - deg_N(u) - deg_N(v)) * |{σ ∈ validPerms D N | σ u = v}| ≤ |{σ | σ u ≠ v}|`. -/
theorem card_validPerms_pair_hit_le {α : Type*} [Fintype α] [DecidableEq α]
    (D N : Finset (α × α)) (u v : α)
    (huD : ∀ p ∈ D, p.1 ≠ u) (hvD : ∀ p ∈ D, p.2 ≠ v) :
    (Fintype.card α - D.card - 1 - (N.filter fun p => p.1 = u).card -
      (N.filter fun p => p.2 = v).card) *
        ((validPerms D N).filter fun σ => σ u = v).card ≤
      ((validPerms D N).filter fun σ => σ u ≠ v).card := by
  set Y := (validPerms D N).filter fun σ => σ u = v
  set Z := (validPerms D N).filter fun σ => σ u ≠ v
  let good : Equiv.Perm α → Finset α := fun σ =>
    univ.filter fun x =>
      x ≠ u ∧ (∀ p ∈ D, p.1 ≠ x) ∧ (u, σ x) ∉ N ∧ (x, v) ∉ N
  have hgood_card : ∀ σ ∈ Y,
      Fintype.card α - D.card - 1 - (N.filter fun p => p.1 = u).card -
        (N.filter fun p => p.2 = v).card ≤ (good σ).card := by
    intro σ _
    let bad1 : Finset α := {u}
    let bad2 : Finset α := D.image Prod.fst
    let bad3 : Finset α := (N.filter fun p => p.1 = u).image fun p => σ.symm p.2
    let bad4 : Finset α := (N.filter fun p => p.2 = v).image Prod.fst
    have hsub : univ \ (bad1 ∪ bad2 ∪ bad3 ∪ bad4) ⊆ good σ := by
      intro x hx
      rw [mem_sdiff, mem_union, mem_union, mem_union] at hx
      rcases hx with ⟨_, hnot⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
      · intro hxu; exact hnot (Or.inl (Or.inl (Or.inl (by simp [bad1, hxu]))))
      · intro p hp hpx
        exact hnot (Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨p, hp, hpx⟩))))
      · intro hmem
        refine hnot (Or.inl (Or.inr (mem_image.mpr ⟨(u, σ x), ?_, by simp⟩)))
        exact mem_filter.mpr ⟨hmem, rfl⟩
      · intro hmem
        refine hnot (Or.inr (mem_image.mpr ⟨(x, v), ?_, rfl⟩))
        exact mem_filter.mpr ⟨hmem, rfl⟩
    have hle := card_le_card hsub
    have hsdiff : Fintype.card α - (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤
        (univ \ (bad1 ∪ bad2 ∪ bad3 ∪ bad4)).card := by
      rw [← card_univ]
      exact le_card_sdiff _ _
    have hunion : (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card ≤
        1 + D.card + (N.filter fun p => p.1 = u).card + (N.filter fun p => p.2 = v).card := by
      calc (bad1 ∪ bad2 ∪ bad3 ∪ bad4).card
          ≤ (bad1 ∪ bad2 ∪ bad3).card + bad4.card := card_union_le _ _
        _ ≤ (bad1 ∪ bad2).card + bad3.card + bad4.card := by gcongr; exact card_union_le _ _
        _ ≤ bad1.card + bad2.card + bad3.card + bad4.card := by gcongr; exact card_union_le _ _
        _ ≤ 1 + D.card + (N.filter fun p => p.1 = u).card +
              (N.filter fun p => p.2 = v).card := by
            have h1 : bad1.card = 1 := card_singleton u
            have h2 : bad2.card ≤ D.card := card_image_le
            have h3 : bad3.card ≤ (N.filter fun p => p.1 = u).card := card_image_le
            have h4 : bad4.card ≤ (N.filter fun p => p.2 = v).card := card_image_le
            omega
    omega
  let f : (Σ _ : Equiv.Perm α, α) → Equiv.Perm α := fun ⟨σ, x⟩ => Equiv.swap (σ x) v * σ
  have hmaps : Set.MapsTo f (Y.sigma good : Set (Σ _ : Equiv.Perm α, α))
      (Z : Set (Equiv.Perm α)) := by
    intro ⟨σ, x⟩ hmem
    simp only [Finset.mem_coe, mem_sigma] at hmem
    rcases hmem with ⟨hσY, hx⟩
    simp only [Y, mem_filter, mem_validPerms] at hσY
    rcases hσY with ⟨⟨hσD, hσN⟩, hσu⟩
    simp only [good, mem_filter, mem_univ, true_and] at hx
    rcases hx with ⟨hxu, hxD, huσx, hxv⟩
    simp only [Finset.mem_coe, Z, mem_filter, mem_validPerms]
    have hσx_ne : σ x ≠ v := by rw [← hσu]; exact σ.injective.ne hxu
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      have hp1u : p.1 ≠ u := huD p hp
      have hp1x : p.1 ≠ x := hxD p hp
      have hσp_ne_v : σ p.1 ≠ v := by rw [hσD p hp]; exact hvD p hp
      have hσp_ne_σx : σ p.1 ≠ σ x := σ.injective.ne hp1x
      simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσp_ne_σx hσp_ne_v]
      exact hσD p hp
    · intro p hp
      by_cases hp1u : p.1 = u
      · rw [hp1u]
        simp only [f, Equiv.Perm.mul_apply, hσu, Equiv.swap_apply_right]
        intro heq
        apply huσx
        have : p = (u, σ x) := Prod.ext hp1u heq.symm
        exact this ▸ hp
      · by_cases hp1x : p.1 = x
        · rw [hp1x]
          simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          intro heq
          apply hxv
          have : p = (x, v) := Prod.ext hp1x heq.symm
          exact this ▸ hp
        · have hσp_ne_v : σ p.1 ≠ v := by rw [← hσu]; exact σ.injective.ne hp1u
          have hσp_ne_σx : σ p.1 ≠ σ x := σ.injective.ne hp1x
          simp only [f, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσp_ne_σx hσp_ne_v]
          exact hσN p hp
    · simp only [f, Equiv.Perm.mul_apply, hσu, Equiv.swap_apply_right]
      exact hσx_ne
  have hinj : Set.InjOn f (Y.sigma good : Set (Σ _ : Equiv.Perm α, α)) := by
    intro ⟨σ₁, x₁⟩ h₁ ⟨σ₂, x₂⟩ h₂ hfeq
    simp only [Finset.mem_coe, mem_sigma] at h₁ h₂
    have hσ₁u : σ₁ u = v := (mem_filter.mp h₁.1).2
    have hσ₂u : σ₂ u = v := (mem_filter.mp h₂.1).2
    have hfx₁ : f ⟨σ₁, x₁⟩ x₁ = v := by simp [f]
    have hfx₂ : f ⟨σ₂, x₂⟩ x₂ = v := by simp [f]
    have hx_eq : x₁ = x₂ := by
      have : f ⟨σ₁, x₁⟩ x₁ = f ⟨σ₁, x₁⟩ x₂ := by rw [hfx₁, hfeq, hfx₂]
      exact (f ⟨σ₁, x₁⟩).injective this
    subst hx_eq
    have hfu : σ₁ x₁ = σ₂ x₁ := by
      have h1 : f ⟨σ₁, x₁⟩ u = σ₁ x₁ := by simp [f, hσ₁u]
      have h2 : f ⟨σ₂, x₁⟩ u = σ₂ x₁ := by simp [f, hσ₂u]
      rw [← h1, hfeq, h2]
    have hσ_eq : σ₁ = σ₂ := by
      have hswap : Equiv.swap (σ₁ x₁) v * σ₁ = Equiv.swap (σ₁ x₁) v * σ₂ := by
        simpa [f, hfu] using hfeq
      exact mul_left_cancel hswap
    subst hσ_eq
    rfl
  have hcard_le : (Y.sigma good).card ≤ Z.card := card_le_card_of_injOn f hmaps hinj
  calc (Fintype.card α - D.card - 1 - (N.filter fun p => p.1 = u).card -
        (N.filter fun p => p.2 = v).card) * Y.card
      = ∑ _σ ∈ Y, (Fintype.card α - D.card - 1 - (N.filter fun p => p.1 = u).card -
          (N.filter fun p => p.2 = v).card) := by
          rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ Y, (good σ).card := sum_le_sum hgood_card
    _ = (Y.sigma good).card := (card_sigma _ _).symm
    _ ≤ Z.card := hcard_le

/-- **Leaf validity switching lemma**: if `M` is a set of pairs unmatched in `D`, then the
permutations in `validPerms D N` avoiding every pair in `M` satisfy
`(M.card - 2 * N.card) * |{σ ∈ validPerms D N | ∀ p ∈ M, σ p.1 ≠ p.2}| ≤ |α| * |validPerms D N|`. -/
theorem card_validPerms_avoid_le {α : Type*} [Fintype α] [DecidableEq α]
    (D N M : Finset (α × α))
    (hMD : ∀ p ∈ M, ∀ q ∈ D, q.1 ≠ p.1 ∧ q.2 ≠ p.2) :
    (M.card - 2 * N.card) *
        ((validPerms D N).filter fun σ => ∀ p ∈ M, σ p.1 ≠ p.2).card ≤
      Fintype.card α * (validPerms D N).card := by
  set G := (validPerms D N).filter fun σ => ∀ p ∈ M, σ p.1 ≠ p.2
  let pairs : Equiv.Perm α → Finset (α × α) := fun σ =>
    M.filter fun p => p ∉ N ∧ (σ.symm p.2, σ p.1) ∉ N
  have hpairs_card : ∀ σ ∈ G, M.card - 2 * N.card ≤ (pairs σ).card := by
    intro σ _
    let bad2 : Finset (α × α) := N.image fun q => (σ.symm q.2, σ q.1)
    have hsub : M \ (N ∪ bad2) ⊆ pairs σ := by
      intro p hp
      rw [mem_sdiff, mem_union] at hp
      rcases hp with ⟨hpM, hnot⟩
      rw [mem_filter]
      refine ⟨hpM, fun hN => hnot (Or.inl hN), fun hN2 => hnot (Or.inr ?_)⟩
      exact mem_image.mpr ⟨(σ.symm p.2, σ p.1), hN2, by simp⟩
    have hle := card_le_card hsub
    have hsdiff : M.card - (N ∪ bad2).card ≤ (M \ (N ∪ bad2)).card := le_card_sdiff _ _
    have hunion : (N ∪ bad2).card ≤ 2 * N.card := by
      have hbad2 : bad2.card ≤ N.card := card_image_le
      have h1 : (N ∪ bad2).card ≤ N.card + bad2.card := card_union_le _ _
      omega
    omega
  let hitSet : Equiv.Perm α → Finset α := fun τ => univ.filter fun z => (z, τ z) ∈ M
  let f : (Σ _ : Equiv.Perm α, α × α) → Equiv.Perm α × α := fun ⟨σ, p⟩ =>
    (Equiv.swap (σ p.1) p.2 * σ, σ.symm p.2)
  let target : Finset (Equiv.Perm α × α) := validPerms D N ×ˢ univ
  have hmaps : Set.MapsTo f (G.sigma pairs : Set (Σ _ : Equiv.Perm α, α × α))
      (target : Set (Equiv.Perm α × α)) := by
    intro ⟨σ, p⟩ hmem
    simp only [Finset.mem_coe, mem_sigma] at hmem
    rcases hmem with ⟨hσG, hp⟩
    simp only [G, mem_filter, mem_validPerms] at hσG
    rcases hσG with ⟨⟨hσD, hσN⟩, hσM⟩
    simp only [pairs, mem_filter] at hp
    rcases hp with ⟨hpM, hpN, hswN⟩
    simp only [Finset.mem_coe, target, mem_product, mem_univ, and_true, mem_validPerms, f]
    refine ⟨?_, ?_⟩
    · intro q hq
      have hq1_ne_p1 : q.1 ≠ p.1 := (hMD p hpM q hq).1
      have hq2_ne_p2 : q.2 ≠ p.2 := (hMD p hpM q hq).2
      have hσq_ne_p2 : σ q.1 ≠ p.2 := by rw [hσD q hq]; exact hq2_ne_p2
      have hσq_ne_σp1 : σ q.1 ≠ σ p.1 := σ.injective.ne hq1_ne_p1
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσq_ne_σp1 hσq_ne_p2]
      exact hσD q hq
    · intro q hq
      by_cases hq1 : q.1 = p.1
      · rw [hq1]
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        intro heq
        exact hpN ((Prod.ext hq1 heq.symm : q = p) ▸ hq)
      · by_cases hq2 : q.1 = σ.symm p.2
        · rw [hq2]
          simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_right]
          intro heq
          exact hswN ((Prod.ext hq2 heq.symm : q = (σ.symm p.2, σ p.1)) ▸ hq)
        · have hσq_ne_σp1 : σ q.1 ≠ σ p.1 := σ.injective.ne hq1
          have hσq_ne_p2 : σ q.1 ≠ p.2 := fun h => hq2 (σ.injective (by simpa using h))
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσq_ne_σp1 hσq_ne_p2]
          exact hσN q hq
  have hinj : Set.InjOn f (G.sigma pairs : Set (Σ _ : Equiv.Perm α, α × α)) := by
    intro ⟨σ₁, p₁⟩ h₁ ⟨σ₂, p₂⟩ h₂ hfeq
    simp only [Finset.mem_coe, mem_sigma] at h₁ h₂
    have hσ₁M : ∀ p ∈ M, σ₁ p.1 ≠ p.2 := (mem_filter.mp h₁.1).2
    have hσ₂M : ∀ p ∈ M, σ₂ p.1 ≠ p.2 := (mem_filter.mp h₂.1).2
    have hp₂M : p₂ ∈ M := (mem_filter.mp h₂.2).1
    rcases Prod.mk.inj hfeq with ⟨hτeq, hxeq⟩
    set τ := Equiv.swap (σ₁ p₁.1) p₁.2 * σ₁
    have hhit₁ : ∀ z ∈ hitSet τ, z = p₁.1 ∨ z = σ₁.symm p₁.2 := by
      intro z hz
      rw [mem_filter] at hz
      by_contra hnot
      push Not at hnot
      have h1 : σ₁ z ≠ σ₁ p₁.1 := σ₁.injective.ne hnot.1
      have h2 : σ₁ z ≠ p₁.2 := fun h => hnot.2 (σ₁.injective (by simpa using h))
      have hτz : τ z = σ₁ z := by
        simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hτz] at hz
      exact hσ₁M (z, σ₁ z) hz.2 rfl
    have hp₂_mem : p₂.1 ∈ hitSet τ := by
      rw [hτeq, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simpa using hp₂M
    have hp₂_ne_x : p₂.1 ≠ σ₂.symm p₂.2 := fun h =>
      hσ₂M p₂ hp₂M (by simpa using congrArg σ₂ h)
    have hp1_eq : p₁.1 = p₂.1 := by
      rcases hhit₁ p₂.1 hp₂_mem with heq | hx
      · exact heq.symm
      · exact absurd (hx.trans hxeq) hp₂_ne_x
    have hp2_eq : p₁.2 = p₂.2 := by
      have h1 : τ p₁.1 = p₁.2 := by simp [τ]
      have h2 : τ p₂.1 = p₂.2 := by rw [hτeq]; simp
      rw [← h1, hp1_eq, h2]
    have hp_eq : p₁ = p₂ := Prod.ext hp1_eq hp2_eq
    have hσp1_eq : σ₁ p₁.1 = σ₂ p₂.1 := by
      have h1 : τ (σ₁.symm p₁.2) = σ₁ p₁.1 := by simp [τ]
      have h2 : τ (σ₂.symm p₂.2) = σ₂ p₂.1 := by rw [hτeq]; simp
      rw [← h1, hxeq, h2]
    have hσ_eq : σ₁ = σ₂ := by
      have hswap : Equiv.swap (σ₁ p₁.1) p₁.2 * σ₁ = Equiv.swap (σ₁ p₁.1) p₁.2 * σ₂ := by
        simpa [τ, hσp1_eq, hp2_eq] using hτeq
      exact mul_left_cancel hswap
    subst hσ_eq
    subst hp_eq
    rfl
  have hcard_le : (G.sigma pairs).card ≤ target.card :=
    card_le_card_of_injOn f hmaps hinj
  have htarget : target.card = Fintype.card α * (validPerms D N).card := by
    simp [target, mul_comm]
  calc (M.card - 2 * N.card) * G.card
      = ∑ _σ ∈ G, (M.card - 2 * N.card) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ σ ∈ G, (pairs σ).card := sum_le_sum hpairs_card
    _ = (G.sigma pairs).card := (card_sigma _ _).symm
    _ ≤ target.card := hcard_le
    _ = Fintype.card α * (validPerms D N).card := htarget

/-- **Slot-permutation switching lemma**: among permutations `τ : Equiv.Perm (Fin (d + 2))`
matching `f` on a set `Q` of queried slots with `j ∉ Q`, the fraction placing one of the two
hidden slots `{d, d + 1}` at position `j` is at most `2 / (d + 2 - |Q|)`. -/
theorem card_slot_hit_le {d : ℕ} (Q : Finset (Fin (d + 2)))
    (f : Fin (d + 2) → Fin (d + 2)) (j : Fin (d + 2)) (hjQ : j ∉ Q) :
    (d + 2 - Q.card) *
        ((univ.filter fun τ : Equiv.Perm (Fin (d + 2)) =>
          (∀ k ∈ Q, τ k = f k) ∧ d ≤ (τ j).val).card) ≤
      2 * (univ.filter fun τ : Equiv.Perm (Fin (d + 2)) => ∀ k ∈ Q, τ k = f k).card := by
  set S_all := univ.filter fun τ : Equiv.Perm (Fin (d + 2)) => ∀ k ∈ Q, τ k = f k
  set S_hit := univ.filter fun τ : Equiv.Perm (Fin (d + 2)) =>
    (∀ k ∈ Q, τ k = f k) ∧ d ≤ (τ j).val
  let avail : Finset (Fin (d + 2)) := univ \ Q.image f
  have havail : d + 2 - Q.card ≤ avail.card := by
    have hs : Fintype.card (Fin (d + 2)) - (Q.image f).card ≤ avail.card := by
      rw [← card_univ]; exact le_card_sdiff _ _
    have hi : (Q.image f).card ≤ Q.card := card_image_le
    rw [Fintype.card_fin] at hs
    omega
  let g : (Equiv.Perm (Fin (d + 2)) × Fin (d + 2)) → Equiv.Perm (Fin (d + 2)) × Bool :=
    fun ⟨τ, a⟩ => (Equiv.swap (τ j) a * τ, decide ((τ j).val = d))
  let dom : Finset (Equiv.Perm (Fin (d + 2)) × Fin (d + 2)) := S_hit ×ˢ avail
  let target : Finset (Equiv.Perm (Fin (d + 2)) × Bool) := S_all ×ˢ univ
  have hmaps : Set.MapsTo g (dom : Set _) (target : Set _) := by
    intro ⟨τ, a⟩ hmem
    rw [Finset.mem_coe, mem_product] at hmem
    have hτ := (mem_filter.mp hmem.1).2
    have ha := mem_sdiff.mp hmem.2
    rw [Finset.mem_coe, mem_product]
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
    intro k hk
    have hτk_ne_τj : τ k ≠ τ j := τ.injective.ne (fun h => hjQ (h ▸ hk))
    have hτk_ne_a : τ k ≠ a := by
      rw [hτ.1 k hk]
      intro hfa
      exact ha.2 (mem_image.mpr ⟨k, hk, hfa⟩)
    simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτk_ne_τj hτk_ne_a]
    exact hτ.1 k hk
  have hinj : Set.InjOn g (dom : Set _) := by
    intro ⟨τ₁, a₁⟩ h₁ ⟨τ₂, a₂⟩ h₂ hgeq
    rw [Finset.mem_coe, mem_product] at h₁ h₂
    have h1 : d ≤ (τ₁ j).val := (mem_filter.mp h₁.1).2.2
    have h2 : d ≤ (τ₂ j).val := (mem_filter.mp h₂.1).2.2
    rcases Prod.mk.inj hgeq with ⟨hτeq, hbeq⟩
    have h1lt : (τ₁ j).val < d + 2 := (τ₁ j).isLt
    have h2lt : (τ₂ j).val < d + 2 := (τ₂ j).isLt
    have hval_eq : τ₁ j = τ₂ j := by
      apply Fin.ext
      by_cases hd₁ : (τ₁ j).val = d
      · have hd₂ : (τ₂ j).val = d := by simpa [hd₁] using hbeq.symm
        omega
      · have hd₂ : (τ₂ j).val ≠ d := by
          intro h; simp [hd₁, h] at hbeq
        omega
    have ha_eq : a₁ = a₂ := by
      have ha1 : (Equiv.swap (τ₁ j) a₁ * τ₁) j = a₁ := by simp
      have ha2 : (Equiv.swap (τ₂ j) a₂ * τ₂) j = a₂ := by simp
      rw [← ha1, hτeq, ha2]
    subst ha_eq
    have hτ_eq : τ₁ = τ₂ := by
      have hswap : Equiv.swap (τ₁ j) a₁ * τ₁ = Equiv.swap (τ₁ j) a₁ * τ₂ := by
        simpa [hval_eq] using hτeq
      exact mul_left_cancel hswap
    subst hτ_eq
    rfl
  have hle : dom.card ≤ target.card := card_le_card_of_injOn g hmaps hinj
  simp only [dom, target, card_product, card_univ, Fintype.card_bool] at hle
  calc (d + 2 - Q.card) * S_hit.card
      ≤ avail.card * S_hit.card := Nat.mul_le_mul_right _ havail
    _ = S_hit.card * avail.card := Nat.mul_comm _ _
    _ ≤ S_all.card * 2 := hle
    _ = 2 * S_all.card := Nat.mul_comm _ _

/-! ### The `3`-Part Clique + Random Bijection Hard Graph Family -/

/-- Vertex inside one part `V_p`: `d + 2` disjoint cliques of size `d + 1`
(cardinality `m = (d + 2) * (d + 1)`). -/
public abbrev PartVert (d : ℕ) : Type := Fin (d + 2) × Fin (d + 1)

/-- Cardinality of a single part `PartVert d` is `(d + 2) * (d + 1)`. -/
theorem card_partVert (d : ℕ) : Fintype.card (PartVert d) = (d + 2) * (d + 1) := by
  simp [PartVert]

/-- Embed the `3 * (d + 2) * (d + 1)` active vertices `Fin 3 × PartVert d` injectively into
`Fin n`. -/
def activeVert {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) :
    Fin 3 × PartVert d ↪ Fin n where
  toFun v :=
    ⟨(d + 1) * ((d + 2) * v.1.val + v.2.1.val) + v.2.2.val, by
      have h1 : v.1.val ≤ 2 := by omega
      have h2 : v.2.1.val < d + 2 := v.2.1.isLt
      have h3 : v.2.2.val < d + 1 := v.2.2.isLt
      have h4 : (d + 2) * v.1.val + v.2.1.val + 1 ≤ 3 * (d + 2) := by nlinarith
      nlinarith⟩
  inj' := by
    intro ⟨p₁, c₁, r₁⟩ ⟨p₂, c₂, r₂⟩ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hr₁ := r₁.isLt
    have hr₂ := r₂.isLt
    have hc₁ := c₁.isLt
    have hc₂ := c₂.isLt
    have hr : r₁.val = r₂.val := by
      have hmod := congrArg (· % (d + 1)) hval
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
      exact hmod
    have hdiv : (d + 2) * p₁.val + c₁.val = (d + 2) * p₂.val + c₂.val := by
      have hq := congrArg (· / (d + 1)) hval
      simp only [Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂,
        add_zero] at hq
      exact hq
    have hc : c₁.val = c₂.val := by
      have hmod := congrArg (· % (d + 2)) hdiv
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] at hmod
      exact hmod
    have hp : p₁.val = p₂.val := by
      have hq := congrArg (· / (d + 2)) hdiv
      simp only [Nat.mul_add_div (Nat.succ_pos (d + 1)), Nat.div_eq_of_lt hc₁,
        Nat.div_eq_of_lt hc₂, add_zero] at hq
      exact hq
    exact Prod.ext (Fin.ext hp) (Prod.ext (Fin.ext hc) (Fin.ext hr))

/-- Decode an active vertex index back into `Option (Fin 3 × PartVert d)`. -/
def decodeVert {n d : ℕ} (_h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (v : Fin n) :
    Option (Fin 3 × PartVert d) :=
  if hv : v.val < 3 * ((d + 2) * (d + 1)) then
    let q := v.val / (d + 1)
    let r := v.val % (d + 1)
    let p := q / (d + 2)
    let c := q % (d + 2)
    have hq_lt : q < 3 * (d + 2) :=
      Nat.div_lt_of_lt_mul (by linarith)
    have hp_lt : p < 3 :=
      Nat.div_lt_of_lt_mul (by linarith)
    some (⟨p, hp_lt⟩, ⟨c, Nat.mod_lt _ (Nat.succ_pos _)⟩, ⟨r, Nat.mod_lt _ (Nat.succ_pos _)⟩)
  else
    none

/-- `decodeVert` is a left inverse to `activeVert`. -/
theorem decodeVert_activeVert {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (x : Fin 3 × PartVert d) :
    decodeVert h3m (activeVert h3m x) = some x := by
  rcases x with ⟨p, c, r⟩
  have hlt : (activeVert h3m (p, c, r)).val < 3 * ((d + 2) * (d + 1)) := by
    have h1 : p.val ≤ 2 := by omega
    have h2 : c.val < d + 2 := c.isLt
    have h3 : r.val < d + 1 := r.isLt
    have h4 : (d + 2) * p.val + c.val + 1 ≤ 3 * (d + 2) := by nlinarith
    change (d + 1) * ((d + 2) * p.val + c.val) + r.val < _
    nlinarith
  simp only [decodeVert, hlt, ↓reduceDIte]
  apply congrArg some
  have hval : (activeVert h3m (p, c, r)).val = (d + 1) * ((d + 2) * p.val + c.val) + r.val := rfl
  have hr : (activeVert h3m (p, c, r)).val % (d + 1) = r.val := by
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hq : (activeVert h3m (p, c, r)).val / (d + 1) = (d + 2) * p.val + c.val := by
    rw [hval, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt r.isLt, add_zero]
  have hc : (activeVert h3m (p, c, r)).val / (d + 1) % (d + 2) = c.val := by
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have hp : (activeVert h3m (p, c, r)).val / (d + 1) / (d + 2) = p.val := by
    rw [hq, Nat.mul_add_div (Nat.succ_pos (d + 1)), Nat.div_eq_of_lt c.isLt, add_zero]
  exact Prod.ext (Fin.ext hp) (Prod.ext (Fin.ext hc) (Fin.ext hr))

/-- `decodeVert h3m v = some x` iff `v = activeVert h3m x`. -/
theorem decodeVert_eq_some_iff {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (v : Fin n) (x : Fin 3 × PartVert d) :
    decodeVert h3m v = some x ↔ v = activeVert h3m x := by
  constructor
  · intro h
    by_cases hv : v.val < 3 * ((d + 2) * (d + 1))
    · simp only [decodeVert, hv, ↓reduceDIte, Option.some.injEq] at h
      subst h
      apply Fin.ext
      change v.val =
        (d + 1) * ((d + 2) * (v.val / (d + 1) / (d + 2)) + v.val / (d + 1) % (d + 2)) +
          v.val % (d + 1)
      rw [Nat.div_add_mod (v.val / (d + 1)) (d + 2), Nat.div_add_mod v.val (d + 1)]
    · simp [decodeVert, hv] at h
  · rintro rfl
    exact decodeVert_activeVert h3m x

/-- Random instance in the hard graph distribution: three independent bijections
`π01, π12, π20` between the three parts plus a random neighbor-slot permutation `slot`
of `Fin (d + 2)` at every active vertex. -/
@[ext]
public structure HardInst (d : ℕ) where
  /-- Bijection matching part `0` to part `1`. -/
  π01 : Equiv.Perm (PartVert d)
  /-- Bijection matching part `1` to part `2`. -/
  π12 : Equiv.Perm (PartVert d)
  /-- Bijection matching part `2` to part `0`. -/
  π20 : Equiv.Perm (PartVert d)
  /-- Independent permutation of the `d + 2` neighbor slots at each active vertex. -/
  slot : (Fin 3 × PartVert d) → Equiv.Perm (Fin (d + 2))
  deriving DecidableEq

/-- Equivalence between `HardInst d` and a 4-way Cartesian product. -/
def hardInstEquiv (d : ℕ) :
    HardInst d ≃
      Equiv.Perm (PartVert d) × Equiv.Perm (PartVert d) × Equiv.Perm (PartVert d) ×
        ((Fin 3 × PartVert d) → Equiv.Perm (Fin (d + 2))) where
  toFun I := (I.π01, I.π12, I.π20, I.slot)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation lemma for `hardInstEquiv`. -/
theorem hardInstEquiv_apply (d : ℕ) (I : HardInst d) :
    hardInstEquiv d I = (I.π01, I.π12, I.π20, I.slot) := by
  unfold hardInstEquiv
  rfl

/-- Inverse evaluation lemma for `hardInstEquiv`. -/
theorem hardInstEquiv_symm_apply (d : ℕ)
    (t : Equiv.Perm (PartVert d) × Equiv.Perm (PartVert d) × Equiv.Perm (PartVert d) ×
      ((Fin 3 × PartVert d) → Equiv.Perm (Fin (d + 2)))) :
    (hardInstEquiv d).symm t = ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ := by
  unfold hardInstEquiv
  rfl

instance (d : ℕ) : Fintype (HardInst d) :=
  Fintype.ofEquiv _ (hardInstEquiv d).symm

instance (d : ℕ) : Nonempty (HardInst d) :=
  ⟨⟨1, 1, 1, fun _ => 1⟩⟩

/-- Adjacency predicate on active vertices `Fin 3 × PartVert d` for instance `I`:
intra-clique edges plus the three cross-part matchings `π01, π12, π20`. -/
def hardAdjActive {d : ℕ} (I : HardInst d) (a b : Fin 3 × PartVert d) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2) ∨
  (a.1 = 0 ∧ b.1 = 1 ∧ I.π01 a.2 = b.2) ∨
  (a.1 = 1 ∧ b.1 = 0 ∧ I.π01 b.2 = a.2) ∨
  (a.1 = 1 ∧ b.1 = 2 ∧ I.π12 a.2 = b.2) ∨
  (a.1 = 2 ∧ b.1 = 1 ∧ I.π12 b.2 = a.2) ∨
  (a.1 = 2 ∧ b.1 = 0 ∧ I.π20 a.2 = b.2) ∨
  (a.1 = 0 ∧ b.1 = 2 ∧ I.π20 b.2 = a.2)

instance {d : ℕ} (I : HardInst d) : DecidableRel (hardAdjActive I) := fun a b =>
  inferInstanceAs (Decidable (
    (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2) ∨
    (a.1 = 0 ∧ b.1 = 1 ∧ I.π01 a.2 = b.2) ∨
    (a.1 = 1 ∧ b.1 = 0 ∧ I.π01 b.2 = a.2) ∨
    (a.1 = 1 ∧ b.1 = 2 ∧ I.π12 a.2 = b.2) ∨
    (a.1 = 2 ∧ b.1 = 1 ∧ I.π12 b.2 = a.2) ∨
    (a.1 = 2 ∧ b.1 = 0 ∧ I.π20 a.2 = b.2) ∨
    (a.1 = 0 ∧ b.1 = 2 ∧ I.π20 b.2 = a.2)))

/-- The simple graph on `Fin n` associated to `I : HardInst d` (with exact degree `Δ = d + 2`
on active vertices and degree `0` on padding vertices). -/
def hardGraph {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (I : HardInst d) :
    SimpleGraph (Fin n) where
  Adj u v :=
    match decodeVert h3m u, decodeVert h3m v with
    | some a, some b => hardAdjActive I a b
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases hu : decodeVert h3m u with
    | none => simp [hu] at h
    | some a =>
      cases hv : decodeVert h3m v with
      | none => simp [hu, hv] at h
      | some b =>
        simp only [hu, hv] at h ⊢
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
        · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))))⟩
  loopless := ⟨by
    intro u h
    cases hu : decodeVert h3m u with
    | none => simp [hu] at h
    | some a =>
      simp only [hu, hardAdjActive] at h
      rcases a with ⟨p, c, r⟩
      rcases h with ⟨_, _, hne⟩ | ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ | ⟨h1, h2, _⟩ |
          ⟨h2, h1, _⟩ | ⟨h2, h0, _⟩ | ⟨h0, h2, _⟩
      · exact hne rfl
      · exact absurd (h0.symm.trans h1) (by decide)
      · exact absurd (h1.symm.trans h0) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact absurd (h2.symm.trans h1) (by decide)
      · exact absurd (h2.symm.trans h0) (by decide)
      · exact absurd (h0.symm.trans h2) (by decide)⟩

/-- Characterization of adjacency in `hardGraph`. -/
theorem hardGraph_adj_iff {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (I : HardInst d)
    (u v : Fin n) :
    (hardGraph h3m I).Adj u v ↔
      match decodeVert h3m u, decodeVert h3m v with
      | some a, some b => hardAdjActive I a b
      | _, _ => False := by
  unfold hardGraph
  rfl

instance {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (I : HardInst d) :
    DecidableRel (hardGraph h3m I).Adj := fun u v =>
  @decidable_of_iff' _ _ (hardGraph_adj_iff h3m I u v) (by
    cases decodeVert h3m u <;> cases decodeVert h3m v <;> exact inferInstance)

/-- Semantic characterization of `hardAdjActive`. -/
theorem hardAdjActive_iff {d : ℕ} (I : HardInst d) (a b : Fin 3 × PartVert d) :
    hardAdjActive I a b ↔
      (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2) ∨
      (a.1 = 0 ∧ b.1 = 1 ∧ I.π01 a.2 = b.2) ∨
      (a.1 = 1 ∧ b.1 = 0 ∧ I.π01 b.2 = a.2) ∨
      (a.1 = 1 ∧ b.1 = 2 ∧ I.π12 a.2 = b.2) ∨
      (a.1 = 2 ∧ b.1 = 1 ∧ I.π12 b.2 = a.2) ∨
      (a.1 = 2 ∧ b.1 = 0 ∧ I.π20 a.2 = b.2) ∨
      (a.1 = 0 ∧ b.1 = 2 ∧ I.π20 b.2 = a.2) := by
  unfold hardAdjActive
  rfl

/-- The `s`-th unpermuted neighbor of active vertex `a = (p, c, r)` for slot code `s : Fin (d + 2)`:
`s < d` gives the `s`-th other vertex in its clique; `s = d` gives the forward cross-part
matching neighbor; `s = d + 1` gives the backward cross-part matching neighbor. -/
def hardNeighborByCode {d : ℕ} (I : HardInst d) (a : Fin 3 × PartVert d)
    (s : Fin (d + 2)) : Fin 3 × PartVert d :=
  if hs : s.val < d then
    (a.1, a.2.1, a.2.2.succAbove ⟨s.val, hs⟩)
  else if s.val = d then
    match a.1 with
    | ⟨0, _⟩ => (1, I.π01 a.2)
    | ⟨1, _⟩ => (2, I.π12 a.2)
    | ⟨2, _⟩ => (0, I.π20 a.2)
  else
    match a.1 with
    | ⟨0, _⟩ => (2, I.π20.symm a.2)
    | ⟨1, _⟩ => (0, I.π01.symm a.2)
    | ⟨2, _⟩ => (1, I.π12.symm a.2)

private theorem hardNeighborByCode_adj {d : ℕ} (I : HardInst d) (a : Fin 3 × PartVert d)
    (s : Fin (d + 2)) : hardAdjActive I a (hardNeighborByCode I a s) := by
  by_cases hs : s.val < d
  · unfold hardNeighborByCode
    simp only [hs, ↓reduceDIte]
    exact Or.inl ⟨rfl, rfl, (Fin.succAbove_ne a.2.2 ⟨s.val, hs⟩).symm⟩
  · by_cases hs2 : s.val = d
    · unfold hardNeighborByCode hardAdjActive
      simp only [hs2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rcases a with ⟨p, x⟩
      fin_cases p <;> simp
    · unfold hardNeighborByCode hardAdjActive
      simp only [hs, ↓reduceDIte, hs2, ↓reduceIte]
      rcases a with ⟨p, x⟩
      fin_cases p <;> simp

private theorem hardNeighborByCode_injective {d : ℕ} (I : HardInst d) (a : Fin 3 × PartVert d) :
    Function.Injective (hardNeighborByCode I a) := by
  intro s₁ s₂ heq
  rcases a with ⟨p, c, r⟩
  by_cases h1 : s₁.val < d <;> by_cases h2 : s₂.val < d
  · simp only [hardNeighborByCode, h1, h2, ↓reduceDIte, Prod.mk.injEq, true_and] at heq
    have hk := Fin.succAbove_right_injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hk)
  · exfalso
    have hp := congrArg Prod.fst heq
    simp only [hardNeighborByCode, h1, h2, ↓reduceDIte] at hp
    by_cases h2' : s₂.val = d
    · simp only [h2', ↓reduceIte] at hp; fin_cases p <;> simp at hp
    · simp only [h2', ↓reduceIte] at hp; fin_cases p <;> simp at hp
  · exfalso
    have hp := congrArg Prod.fst heq
    simp only [hardNeighborByCode, h1, h2, ↓reduceDIte] at hp
    by_cases h1' : s₁.val = d
    · simp only [h1', ↓reduceIte] at hp; fin_cases p <;> simp at hp
    · simp only [h1', ↓reduceIte] at hp; fin_cases p <;> simp at hp
  · by_cases h1' : s₁.val = d <;> by_cases h2' : s₂.val = d
    · exact Fin.ext (h1'.trans h2'.symm)
    · exfalso
      have hp := congrArg Prod.fst heq
      simp only [hardNeighborByCode, h2, ↓reduceDIte, h1', h2', ↓reduceIte] at hp
      fin_cases p <;> simp at hp
    · exfalso
      have hp := congrArg Prod.fst heq
      simp only [hardNeighborByCode, h1, ↓reduceDIte, h1', h2', ↓reduceIte] at hp
      fin_cases p <;> simp at hp
    · exact Fin.ext (by have := s₁.isLt; have := s₂.isLt; omega)

private theorem exists_hardNeighborByCode_of_adj {d : ℕ} (I : HardInst d)
    {a b : Fin 3 × PartVert d} (h : hardAdjActive I a b) :
    ∃ s : Fin (d + 2), hardNeighborByCode I a s = b := by
  rcases a with ⟨pa, ca, ra⟩
  rcases b with ⟨pb, cb, rb⟩
  rcases h with ⟨hp, hc, hr⟩ | ⟨h0, h1, hπ⟩ | ⟨h1, h0, hπ⟩ | ⟨h1, h2, hπ⟩ |
      ⟨h2, h1, hπ⟩ | ⟨h2, h0, hπ⟩ | ⟨h0, h2, hπ⟩
  · subst hp hc
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hr.symm
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    simp [hardNeighborByCode, k.isLt, hk]
  · subst h0 h1
    refine ⟨⟨d, by omega⟩, ?_⟩
    simpa [hardNeighborByCode] using hπ
  · subst h1 h0
    refine ⟨⟨d + 1, by omega⟩, ?_⟩
    simp only [hardNeighborByCode, show ¬ d + 1 < d by omega, show ¬ d + 1 = d by omega,
      ↓reduceDIte, ↓reduceIte]
    exact Prod.ext rfl (I.π01.injective (by simpa using hπ.symm))
  · subst h1 h2
    refine ⟨⟨d, by omega⟩, ?_⟩
    simpa [hardNeighborByCode] using hπ
  · subst h2 h1
    refine ⟨⟨d + 1, by omega⟩, ?_⟩
    simp only [hardNeighborByCode, show ¬ d + 1 < d by omega, show ¬ d + 1 = d by omega,
      ↓reduceDIte, ↓reduceIte]
    exact Prod.ext rfl (I.π12.injective (by simpa using hπ.symm))
  · subst h2 h0
    refine ⟨⟨d, by omega⟩, ?_⟩
    simpa [hardNeighborByCode] using hπ
  · subst h0 h2
    refine ⟨⟨d + 1, by omega⟩, ?_⟩
    simp only [hardNeighborByCode, show ¬ d + 1 < d by omega, show ¬ d + 1 = d by omega,
      ↓reduceDIte, ↓reduceIte]
    exact Prod.ext rfl (I.π20.injective (by simpa using hπ.symm))

/-- The adjacency-list representation of `hardGraph h3m I` induced by `I.slot`. -/
def hardAdjList {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (I : HardInst d) :
    AdjacencyList (hardGraph h3m I) where
  nbr v j :=
    match decodeVert h3m v with
    | none => none
    | some a =>
      if hj : j.val < d + 2 then
        some (activeVert h3m (hardNeighborByCode I a (I.slot a ⟨j.val, hj⟩)))
      else
        none
  isSome_mono := by
    intro v j₁ j₂ hle hs
    cases hv : decodeVert h3m v with
    | none => simp [hv] at hs
    | some a =>
      simp only [hv] at hs ⊢
      by_cases hj₂ : j₂.val < d + 2
      · have hj₁ : j₁.val < d + 2 := lt_of_le_of_lt hle hj₂
        simp [hj₁]
      · simp [hj₂] at hs
  mem_iff_adj := by
    intro v u
    cases hv : decodeVert h3m v with
    | none => simp [hardGraph, hv]
    | some a =>
      constructor
      · rintro ⟨j, hj⟩
        by_cases hlt : j.val < d + 2
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hj
          subst hj
          simp only [hardGraph, hv, decodeVert_activeVert]
          exact hardNeighborByCode_adj I a _
        · simp [hlt] at hj
      · intro hadj
        simp only [hardGraph, hv] at hadj
        cases hu : decodeVert h3m u with
        | none => simp [hu] at hadj
        | some b =>
          simp only [hu] at hadj
          obtain ⟨s, hs⟩ := exists_hardNeighborByCode_of_adj I hadj
          let j₀ : Fin (d + 2) := (I.slot a).symm s
          have hj_lt : j₀.val < n := by
            have : d + 2 ≤ 3 * ((d + 2) * (d + 1)) := by nlinarith
            omega
          refine ⟨⟨j₀.val, hj_lt⟩, ?_⟩
          simp only [j₀.isLt, ↓reduceDIte, Fin.eta]
          rw [show I.slot a j₀ = s from Equiv.apply_symm_apply _ _, hs,
            (decodeVert_eq_some_iff h3m u b).mp hu]
  injective := by
    intro v j₁ j₂ u h₁ h₂
    cases hv : decodeVert h3m v with
    | none => simp [hv] at h₁
    | some a =>
      simp only [hv] at h₁ h₂
      by_cases hj₁ : j₁.val < d + 2 <;> by_cases hj₂ : j₂.val < d + 2
      · simp only [hj₁, ↓reduceDIte, Option.some.injEq] at h₁
        simp only [hj₂, ↓reduceDIte, Option.some.injEq] at h₂
        have hcode := hardNeighborByCode_injective I a
          ((activeVert h3m).injective (h₁.trans h₂.symm))
        have hslot := (I.slot a).injective hcode
        exact Fin.ext (by simpa using congrArg Fin.val hslot)
      · simp [hj₂] at h₂
      · simp [hj₁] at h₁
      · simp [hj₁] at h₁

/-- The graph oracle of `hardGraph h3m I` backed by `hardAdjList h3m I`. -/
def hardOracle {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (I : HardInst d) :
    GraphOracle (hardGraph h3m I) :=
  ⟨hardAdjList h3m I⟩

/-- Neighbor query formula for `hardOracle`. -/
theorem hardOracle_answer_neighbor {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (I : HardInst d) (v j : Fin n) :
    (hardOracle h3m I).answer (.neighbor v j) =
      match decodeVert h3m v with
      | none => none
      | some a =>
        if hj : j.val < d + 2 then
          some (activeVert h3m (hardNeighborByCode I a (I.slot a ⟨j.val, hj⟩)))
        else
          none := by
  rw [GraphOracle.answer_neighbor]
  unfold hardOracle hardAdjList
  rfl

/-- Equation lemma for `hardNeighborByCode` on clique slots (`s < d`). -/
theorem hardNeighborByCode_of_lt {d : ℕ} (I : HardInst d) (a : Fin 3 × PartVert d)
    {s : Fin (d + 2)} (hs : s.val < d) :
    hardNeighborByCode I a s = (a.1, a.2.1, a.2.2.succAbove ⟨s.val, hs⟩) := by
  unfold hardNeighborByCode
  simp [hs]

/-- Equation lemma for `hardNeighborByCode` on the forward cross-part slot (`s = d`). -/
theorem hardNeighborByCode_of_eq_d {d : ℕ} (I : HardInst d) (a : Fin 3 × PartVert d)
    {s : Fin (d + 2)} (hs : s.val = d) :
    hardNeighborByCode I a s =
      match a.1 with
      | ⟨0, _⟩ => (1, I.π01 a.2)
      | ⟨1, _⟩ => (2, I.π12 a.2)
      | ⟨2, _⟩ => (0, I.π20 a.2) := by
  unfold hardNeighborByCode
  simp only [hs, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
  rcases a with ⟨p, x⟩
  fin_cases p <;> rfl

/-- Equation lemma for `hardNeighborByCode` on the backward cross-part slot (`s = d + 1`). -/
theorem hardNeighborByCode_of_eq_succ {d : ℕ} (I : HardInst d) (a : Fin 3 × PartVert d)
    {s : Fin (d + 2)} (hs : s.val = d + 1) :
    hardNeighborByCode I a s =
      match a.1 with
      | ⟨0, _⟩ => (2, I.π20.symm a.2)
      | ⟨1, _⟩ => (0, I.π01.symm a.2)
      | ⟨2, _⟩ => (1, I.π12.symm a.2) := by
  unfold hardNeighborByCode
  have h1 : ¬ s.val < d := by omega
  have h2 : ¬ s.val = d := by omega
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  rcases a with ⟨p, x⟩
  fin_cases p <;> rfl

/-- Every active vertex of `hardGraph h3m I` has exact degree `d + 2`, and every padding vertex
has degree `0`; hence `(hardGraph h3m I).maxDegree = d + 2`. -/
theorem maxDegree_hardGraph {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (I : HardInst d) :
    (hardGraph h3m I).maxDegree = d + 2 := by
  have hd_lt_n : d + 2 ≤ n := by
    have : d + 2 ≤ 3 * ((d + 2) * (d + 1)) := by nlinarith
    omega
  have hdeg_active : ∀ a : Fin 3 × PartVert d,
      (hardGraph h3m I).degree (activeVert h3m a) = d + 2 := by
    intro a
    have hlt_iff := (hardAdjList h3m I).isSome_iff_lt_degree (activeVert h3m a)
    have hge : d + 2 ≤ (hardGraph h3m I).degree (activeVert h3m a) := by
      have h1 : d + 1 < (hardGraph h3m I).degree (activeVert h3m a) :=
        (hlt_iff ⟨d + 1, by omega⟩).mp (by simp [hardAdjList, decodeVert_activeVert])
      omega
    have hle : (hardGraph h3m I).degree (activeVert h3m a) ≤ d + 2 := by
      by_cases hlt : d + 2 < n
      · have hnot : ¬ ((hardAdjList h3m I).nbr (activeVert h3m a) ⟨d + 2, hlt⟩).isSome := by
          simp [hardAdjList, decodeVert_activeVert]
        rw [hlt_iff] at hnot
        have hnot' : ¬ d + 2 < (hardGraph h3m I).degree (activeVert h3m a) := hnot
        omega
      · have hcard := (hardGraph h3m I).degree_lt_card_verts (activeVert h3m a)
        rw [Fintype.card_fin] at hcard
        omega
    omega
  have hdeg_le : ∀ v : Fin n, (hardGraph h3m I).degree v ≤ d + 2 := by
    intro v
    cases hv : decodeVert h3m v with
    | some a =>
      rw [(decodeVert_eq_some_iff h3m v a).mp hv, hdeg_active]
    | none =>
      have hzero : (hardGraph h3m I).degree v = 0 := by
        by_contra hpos
        have hlt0 : 0 < (hardGraph h3m I).degree v := Nat.pos_of_ne_zero hpos
        have hn0 : 0 < n := by omega
        have hs := ((hardAdjList h3m I).isSome_iff_lt_degree v ⟨0, hn0⟩).mpr hlt0
        simp [hardAdjList, hv] at hs
      omega
  refine le_antisymm ((hardGraph h3m I).maxDegree_le_of_forall_degree_le _ hdeg_le) ?_
  let a₀ : Fin 3 × PartVert d := (0, ⟨0, by omega⟩, ⟨0, by omega⟩)
  rw [← hdeg_active a₀]
  exact (hardGraph h3m I).degree_le_maxDegree (activeVert h3m a₀)

/-! ### Cauchy–Schwarz Monochromatic Cross-Part Pair Lower Bound -/

/-- A coloring `c : Fin n → Fin (2 * (d + 2))` is valid on the base cliques `G₀` if no two
distinct vertices in the same part and same clique share a color. -/
@[expose]
def IsBaseCliqueValid {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (c : Fin n → Fin (2 * (d + 2))) : Prop :=
  ∀ (p : Fin 3) (cl : Fin (d + 2)) (r₁ r₂ : Fin (d + 1)),
    r₁ ≠ r₂ → c (activeVert h3m (p, cl, r₁)) ≠ c (activeVert h3m (p, cl, r₂))

/-- Every coloring valid on `hardGraph h3m I` is valid on the base cliques. -/
theorem IsValidColoring.isBaseCliqueValid {n d : ℕ} {h3m : 3 * ((d + 2) * (d + 1)) ≤ n}
    {I : HardInst d} {c : Fin n → Fin (2 * (d + 2))}
    (hc : IsValidColoring (hardGraph h3m I) c) : IsBaseCliqueValid h3m c := by
  intro p cl r₁ r₂ hne
  apply (isValidColoring_iff.mp hc)
  simp only [hardGraph, decodeVert_activeVert]
  exact Or.inl ⟨rfl, rfl, hne⟩

/-- The finset of monochromatic pairs `(x, y) ∈ PartVert d × PartVert d` between parts `p₁`
and `p₂` under coloring `c`. -/
def crossMonoPairs {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (c : Fin n → Fin (2 * (d + 2))) (p₁ p₂ : Fin 3) :
    Finset (PartVert d × PartVert d) :=
  univ.filter fun xy => c (activeVert h3m (p₁, xy.1)) = c (activeVert h3m (p₂, xy.2))

/-- Membership characterization for `crossMonoPairs`. -/
theorem mem_crossMonoPairs {n d : ℕ} {h3m : 3 * ((d + 2) * (d + 1)) ≤ n}
    {c : Fin n → Fin (2 * (d + 2))} {p₁ p₂ : Fin 3} {xy : PartVert d × PartVert d} :
    xy ∈ crossMonoPairs h3m c p₁ p₂ ↔
      c (activeVert h3m (p₁, xy.1)) = c (activeVert h3m (p₂, xy.2)) := by
  simp [crossMonoPairs]

/-- **Cauchy–Schwarz cross-part monochromatic pair lower bound**: for any coloring `c` valid on
the base cliques, the three cross-part monochromatic pair sets satisfy
`4 * (|P₀₁| + |P₁₂| + |P₂₀|) ≥ 3 * (d + 2) * (d + 1) * (d - 1)`. -/
theorem crossMonoPairs_sum_ge {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (c : Fin n → Fin (2 * (d + 2))) (hc : IsBaseCliqueValid h3m c) :
    3 * ((d + 2) * (d + 1)) * (d - 1) ≤
      4 * ((crossMonoPairs h3m c 0 1).card + (crossMonoPairs h3m c 1 2).card +
        (crossMonoPairs h3m c 2 0).card) := by
  let s : Fin 3 → Fin (2 * (d + 2)) → ℕ := fun p γ =>
    (univ.filter fun x : PartVert d => c (activeVert h3m (p, x)) = γ).card
  have hs_le : ∀ p γ, s p γ ≤ d + 2 := by
    intro p γ
    let f : PartVert d → Fin (d + 2) := Prod.fst
    have hinj : Set.InjOn f (univ.filter fun x : PartVert d => c (activeVert h3m (p, x)) = γ) := by
      intro x₁ hx₁ x₂ hx₂ hcl
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx₁ hx₂
      rcases x₁ with ⟨cl₁, r₁⟩
      rcases x₂ with ⟨cl₂, r₂⟩
      dsimp only [f] at hcl
      subst hcl
      by_contra hne
      have hr : r₁ ≠ r₂ := fun h => hne (by subst h; rfl)
      exact hc p cl₁ r₁ r₂ hr (hx₁.trans hx₂.symm)
    calc s p γ ≤ (univ : Finset (Fin (d + 2))).card :=
          card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
      _ = d + 2 := by simp
  have hs_sum : ∀ p, ∑ γ : Fin (2 * (d + 2)), s p γ = (d + 2) * (d + 1) := by
    intro p
    have hcard : ∑ γ : Fin (2 * (d + 2)), s p γ = (univ : Finset (PartVert d)).card := by
      simpa [s] using (Finset.card_eq_sum_card_fiberwise
        (f := fun x : PartVert d => c (activeVert h3m (p, x)))
        (s := (univ : Finset (PartVert d))) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [hcard, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hP_eq : ∀ p₁ p₂, (crossMonoPairs h3m c p₁ p₂).card =
      ∑ γ : Fin (2 * (d + 2)), s p₁ γ * s p₂ γ := by
    intro p₁ p₂
    rw [crossMonoPairs]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun xy : PartVert d × PartVert d => c (activeVert h3m (p₁, xy.1)))
      (s := univ.filter fun xy : PartVert d × PartVert d =>
        c (activeVert h3m (p₁, xy.1)) = c (activeVert h3m (p₂, xy.2)))
      (t := univ) (fun _ _ => mem_univ _)
    rw [hfib]
    refine sum_congr rfl fun γ _ => ?_
    have heq : (univ.filter fun xy : PartVert d × PartVert d =>
          c (activeVert h3m (p₁, xy.1)) = c (activeVert h3m (p₂, xy.2))).filter
        (fun xy => c (activeVert h3m (p₁, xy.1)) = γ) =
        (univ.filter fun x : PartVert d => c (activeVert h3m (p₁, x)) = γ) ×ˢ
        (univ.filter fun y : PartVert d => c (activeVert h3m (p₂, y)) = γ) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨hxy, hx⟩; exact ⟨hx, hxy.symm.trans hx⟩
      · rintro ⟨hx, hy⟩; exact ⟨hx.trans hy.symm, hx⟩
    rw [heq, card_product]
  set m : ℕ := (d + 2) * (d + 1)
  have hCS : (3 * (m : ℤ)) ^ 2 ≤
      (2 * ((d : ℤ) + 2)) * ∑ γ : Fin (2 * (d + 2)),
        ((s 0 γ : ℤ) + (s 1 γ : ℤ) + (s 2 γ : ℤ)) ^ 2 := by
    have htot : ∑ γ : Fin (2 * (d + 2)), ((s 0 γ : ℤ) + (s 1 γ : ℤ) + (s 2 γ : ℤ)) = 3 * m := by
      simp only [sum_add_distrib]
      have h0 : ∑ γ, (s 0 γ : ℤ) = m := by exact_mod_cast hs_sum 0
      have h1 : ∑ γ, (s 1 γ : ℤ) = m := by exact_mod_cast hs_sum 1
      have h2 : ∑ γ, (s 2 γ : ℤ) = m := by exact_mod_cast hs_sum 2
      omega
    have hsq := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (2 * (d + 2)))))
      (f := fun γ => (s 0 γ : ℤ) + (s 1 γ : ℤ) + (s 2 γ : ℤ))
    rw [htot, card_univ, Fintype.card_fin] at hsq
    simpa [Nat.cast_mul, Nat.cast_add] using hsq
  have hsq_le : ∑ γ : Fin (2 * (d + 2)),
      ((s 0 γ : ℤ) ^ 2 + (s 1 γ : ℤ) ^ 2 + (s 2 γ : ℤ) ^ 2) ≤
      ((d : ℤ) + 2) * (3 * m) := by
    have hpt : ∀ p, ∑ γ : Fin (2 * (d + 2)), (s p γ : ℤ) ^ 2 ≤ ((d : ℤ) + 2) * m := by
      intro p
      calc ∑ γ, (s p γ : ℤ) ^ 2
          ≤ ∑ γ, ((d : ℤ) + 2) * (s p γ : ℤ) := by
            refine sum_le_sum fun γ _ => ?_
            have hle : (s p γ : ℤ) ≤ (d : ℤ) + 2 := by exact_mod_cast hs_le p γ
            nlinarith
        _ = ((d : ℤ) + 2) * ∑ γ, (s p γ : ℤ) := (mul_sum _ _ _).symm
        _ = ((d : ℤ) + 2) * m := by
            have hp : ∑ γ, (s p γ : ℤ) = m := by exact_mod_cast hs_sum p
            rw [hp]
    simp only [sum_add_distrib]
    linarith [hpt 0, hpt 1, hpt 2]
  have hid : ∑ γ : Fin (2 * (d + 2)),
      ((s 0 γ : ℤ) + (s 1 γ : ℤ) + (s 2 γ : ℤ)) ^ 2 =
      ∑ γ : Fin (2 * (d + 2)), ((s 0 γ : ℤ) ^ 2 + (s 1 γ : ℤ) ^ 2 + (s 2 γ : ℤ) ^ 2) +
      2 * (∑ γ, (s 0 γ : ℤ) * (s 1 γ : ℤ) + ∑ γ, (s 1 γ : ℤ) * (s 2 γ : ℤ) +
        ∑ γ, (s 2 γ : ℤ) * (s 0 γ : ℤ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun γ _ => by ring
  set P : ℤ := ∑ γ, (s 0 γ : ℤ) * (s 1 γ : ℤ) + ∑ γ, (s 1 γ : ℤ) * (s 2 γ : ℤ) +
    ∑ γ, (s 2 γ : ℤ) * (s 0 γ : ℤ)
  have hP_int : (3 * m * (d - 1) : ℤ) ≤ 4 * P := by
    have hmul : (9 * (m : ℤ) ^ 2) ≤ (2 * ((d : ℤ) + 2)) * (((d : ℤ) + 2) * (3 * m) + 2 * P) := by
      have : (3 * (m : ℤ)) ^ 2 = 9 * (m : ℤ) ^ 2 := by ring
      rw [hid] at hCS
      nlinarith
    have hm_eq : (m : ℤ) = ((d : ℤ) + 2) * ((d : ℤ) + 1) := by
      simp [m, Nat.cast_mul, Nat.cast_add]
    have hpos : (0 : ℤ) < (d : ℤ) + 2 := by positivity
    have hcancel : ((d : ℤ) + 2) * (3 * m * ((d : ℤ) - 1)) ≤ ((d : ℤ) + 2) * (4 * P) := by
      nlinarith
    exact le_of_mul_le_mul_left hcancel hpos
  have hP_cast : P = (((crossMonoPairs h3m c 0 1).card + (crossMonoPairs h3m c 1 2).card +
      (crossMonoPairs h3m c 2 0).card : ℕ) : ℤ) := by
    rw [hP_eq 0 1, hP_eq 1 2, hP_eq 2 0]
    push_cast [P]
    rfl
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hfinal : ((3 * m * (d - 1) : ℕ) : ℤ) ≤
        ((4 * ((crossMonoPairs h3m c 0 1).card + (crossMonoPairs h3m c 1 2).card +
          (crossMonoPairs h3m c 2 0).card) : ℕ) : ℤ) := by
      have hR : ((4 * ((crossMonoPairs h3m c 0 1).card + (crossMonoPairs h3m c 1 2).card +
          (crossMonoPairs h3m c 2 0).card) : ℕ) : ℤ) = 4 * P := by
        rw [Nat.cast_mul, ← hP_cast]
        rfl
      rw [hR, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd1]
      simpa using hP_int
    exact_mod_cast hfinal

end Papers.arxiv_2102_07089
