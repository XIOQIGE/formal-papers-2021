module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.CubeReduction

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $L_\infty$ Stability on the Symmetric Group

Section 4 of Filmus (2021): the sparse $L_\infty$ representation (`lem_linf_sparse`), the
sporadic $L_\infty$ representation (`lem_linf_sporadic`), the asymptotic $L_\infty$ dictator
structure theorem (`lem_linf_sum_of_cosets`), and the full $L_\infty$ stability theorem for all
$n \ge 1$ (`thm_main_4`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.lem_linf_sparse`: Lemma 4.2, proved for
  all $\varepsilon < 1 / 4$.
- `Papers.arxiv_2107_07833.lem_linf_sporadic`: Lemma 4.3.
- `Papers.arxiv_2107_07833.lem_linf_sum_of_cosets`: Lemma 4.4.
- `Papers.arxiv_2107_07833.thm_main_4`: Theorem 1.4.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 4.2: `Papers.arxiv_2107_07833.lem_linf_sparse`.
  - Section 4.3: `Papers.arxiv_2107_07833.lem_linf_sporadic`.
  - Section 4.4:
    `Papers.arxiv_2107_07833.lem_linf_sum_of_cosets`.
  - Theorem 1.4: `Papers.arxiv_2107_07833.thm_main_4`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Helper Lemmas for Transpositions, Cube Sparsity, and Modes -/

section LinfHelpers

private lemma extend_perm_step {α : Type*} (σ : Equiv.Perm α) (S : Finset α) (a b : α)
    (ha : a ∉ S) (hb : ∀ x ∈ S, σ x ≠ b) :
    ∃ τ : Equiv.Perm α, (∀ x ∈ S, τ x = σ x) ∧ τ a = b := by
  classical
  exact ⟨σ.trans (Equiv.swap (σ a) b), fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (σ.injective h ▸ hx)) (hb x hx), by simp⟩

private lemma exists_perm_two {α : Type*} (i₁ i₂ j₁ j₂ : α) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    ∃ π : Equiv.Perm α, π i₁ = j₁ ∧ π i₂ = j₂ := by
  classical
  obtain ⟨τ, hk, h₂⟩ := extend_perm_step (Equiv.swap i₁ j₁) {i₁} i₂ j₂ (by simp [hi.symm])
    fun x hx ↦ by rw [Finset.mem_singleton.mp hx, Equiv.swap_apply_left]; exact hj
  exact ⟨τ, (hk i₁ (by simp)).trans (Equiv.swap_apply_left i₁ j₁), h₂⟩

private lemma exists_perm_four {α : Type*} (i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : α)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (k12 : j₁ ≠ j₂) (k13 : j₁ ≠ j₃) (k14 : j₁ ≠ j₄)
    (k23 : j₂ ≠ j₃) (k24 : j₂ ≠ j₄) (k34 : j₃ ≠ j₄) :
    ∃ π : Equiv.Perm α, π i₁ = j₁ ∧ π i₂ = j₂ ∧ π i₃ = j₃ ∧ π i₄ = j₄ := by
  classical
  obtain ⟨σ₂, hs1, hs2⟩ := exists_perm_two i₁ i₂ j₁ j₂ h12 k12
  obtain ⟨σ₃, hk3, h3⟩ := extend_perm_step σ₂ {i₁, i₂} i₃ j₃
    (by simp [h13.symm, h23.symm]) fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [hs1, k13]
      · rw [Finset.mem_singleton.mp hx]; simp [hs2, k23]
  have hs1' : σ₃ i₁ = j₁ := (hk3 i₁ (by simp)).trans hs1
  have hs2' : σ₃ i₂ = j₂ := (hk3 i₂ (by simp)).trans hs2
  obtain ⟨σ₄, hk4, h4⟩ := extend_perm_step σ₃ {i₁, i₂, i₃} i₄ j₄
    (by simp [h14.symm, h24.symm, h34.symm]) fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [hs1', k14]
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hs2', k24]
        · rw [Finset.mem_singleton.mp hx]; simp [h3, k34]
  exact ⟨σ₄, (hk4 i₁ (by simp)).trans hs1', (hk4 i₂ (by simp)).trans hs2',
    (hk4 i₃ (by simp)).trans h3, h4⟩

private lemma linear_sum_permCoord_apply {n : ℕ} (e : ℝ) (c : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    (e + ∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j π) =
      e + ∑ i : Fin n, c i (π i) := by
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (π i)
    (fun j _ hj ↦ by rw [permCoord_of_ne hj.symm, mul_zero])
    (fun hm ↦ absurd (Finset.mem_univ _) hm), permCoord_apply_self, mul_one]

private lemma swap_sub_eq_rectMinor {n : ℕ} (e : ℝ) (c : Fin n → Fin n → ℝ)
    {f : Equiv.Perm (Fin n) → ℝ}
    (hf : ∀ π, f π = e + ∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j π)
    (α : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) :
    f α - f ((Equiv.swap i₁ i₂).trans α) = rectMinor c i₁ i₂ (α i₁) (α i₂) := by
  rw [hf α, hf ((Equiv.swap i₁ i₂).trans α), linear_sum_permCoord_apply,
    linear_sum_permCoord_apply]
  have hdiff : (∑ i : Fin n, c i (α i)) -
      (∑ i : Fin n, c i (((Equiv.swap i₁ i₂).trans α) i)) =
      (∑ i ∈ ({i₁, i₂} : Finset (Fin n)),
        (c i (α i) - c i (((Equiv.swap i₁ i₂).trans α) i))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset _))]
    intro i _ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    simp [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2]
  have hrhs : rectMinor c i₁ i₂ (α i₁) (α i₂) =
      ∑ i ∈ ({i₁, i₂} : Finset (Fin n)),
        (c i (α i) - c i (((Equiv.swap i₁ i₂).trans α) i)) := by
    rw [Finset.sum_pair hi]
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, rectMinor_apply]
    ring
  linarith

private lemma two_swap_sub_eq_rectMinor {n : ℕ} (e : ℝ) (c : Fin n → Fin n → ℝ)
    {f : Equiv.Perm (Fin n) → ℝ}
    (hf : ∀ π, f π = e + ∑ i : Fin n, ∑ j : Fin n, c i j * permCoord i j π)
    (α : Equiv.Perm (Fin n)) {i₁ i₂ i₃ i₄ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄) :
    f α - f (((Equiv.swap i₁ i₂).trans (Equiv.swap i₃ i₄)).trans α) =
      rectMinor c i₁ i₂ (α i₁) (α i₂) + rectMinor c i₃ i₄ (α i₃) (α i₄) := by
  let β := (Equiv.swap i₃ i₄).trans α
  have h1 := swap_sub_eq_rectMinor e c hf α h34
  have h2 := swap_sub_eq_rectMinor e c hf β h12
  have hcomp : (Equiv.swap i₁ i₂).trans β =
      ((Equiv.swap i₁ i₂).trans (Equiv.swap i₃ i₄)).trans α := rfl
  have hβ1 : β i₁ = α i₁ := by
    simp [β, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h13 h14]
  have hβ2 : β i₂ = α i₂ := by
    simp [β, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h23 h24]
  rw [hcomp, hβ1, hβ2] at h2
  linarith

private lemma eq_of_swap_invariant_on {α : Type*} [Finite α] [DecidableEq α] {p : α → Prop}
    {f : Equiv.Perm α → ℝ}
    (hswap : ∀ (π : Equiv.Perm α) {x y : α}, p x → p y → x ≠ y → f (π * Equiv.swap x y) = f π)
    {π₁ π₂ : Equiv.Perm α} (hfix : ∀ x : α, ¬ p x → π₁ x = π₂ x) : f π₁ = f π₂ := by
  classical
  have hsub : ∀ σ : Equiv.Perm (Subtype p), f (π₂ * Equiv.Perm.ofSubtype σ) = f π₂ := fun σ ↦
    Equiv.Perm.swap_induction_on' σ (by simp) fun τ x y hxy ih ↦ by
      rw [map_mul, Equiv.Perm.ofSubtype_swap_eq, ← mul_assoc]
      exact (hswap (π₂ * Equiv.Perm.ofSubtype τ) x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)).trans ih
  let g : Equiv.Perm α := π₂⁻¹ * π₁
  have hg_fix : ∀ x : α, ¬ p x → g x = x := fun x hx ↦ by simp [g, hfix x hx]
  have hg_mem : ∀ x : α, p (g x) ↔ p x := fun x ↦
    not_iff_not.mp ⟨fun hgx ↦ by rwa [← g.injective (hg_fix (g x) hgx).symm] at hgx,
      fun hx ↦ by rwa [hg_fix x hx]⟩
  have hge := Equiv.Perm.ofSubtype_subtypePerm (f := g) hg_mem fun x hne ↦
    by_contra fun hx ↦ hne (hg_fix x hx)
  exact (show f π₁ = f (π₂ * g) by simp [g]).trans (hge ▸ hsub _)

private lemma cube_linf_coeff_sparse {ι : Type*} [Fintype ι]
    (c : ℝ) (cVec : ι → ℝ) {ε : ℝ}
    (hdist : ∀ x : ι → Bool, distZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x) ≤ ε)
    (hε : ε < 1 / 4) :
    (Finset.univ.filter fun i : ι ↦ ¬ |cVec i| ≤ 2 * ε).card ≤ 1 := by
  classical
  let f : (ι → Bool) → ℝ := fun x ↦ c + ∑ i : ι, cVec i * cubeCoord01 i x
  let g : (ι → Bool) → ℝ := fun x ↦ roundZeroOne (f x)
  have hg : IsCubeDictatorOrConst01 g := fkn_cube_linf c cVec hdist hε
  have hbound : ∀ k : ι,
      (∀ x : ι → Bool, g (Function.update x k true) = g (Function.update x k false)) →
      |cVec k| ≤ 2 * ε := fun k hk ↦ by
    let x0 := Function.update (fun _ : ι ↦ false) k false
    let x1 := Function.update (fun _ : ι ↦ false) k true
    have hdiff : f x1 - f x0 = cVec k := by
      have hs : (∑ i : ι, cVec i * cubeCoord01 i x1) -
          (∑ i : ι, cVec i * cubeCoord01 i x0) = cVec k := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k
          (fun i _ hik ↦ by simp [x0, x1, cubeCoord01_update_of_ne hik])
          (fun hm ↦ absurd (Finset.mem_univ k) hm)]
        simp [x0, x1]
      dsimp [f]; linarith
    have heq : g x1 = g x0 := hk (fun _ ↦ false)
    have hx0 : |f x0 - g x0| ≤ ε := (abs_sub_roundZeroOne (f x0)).trans_le (hdist x0)
    have hx1 : |f x1 - g x1| ≤ ε := (abs_sub_roundZeroOne (f x1)).trans_le (hdist x1)
    rw [← hdiff]
    calc |f x1 - f x0| = |(f x1 - g x1) - (f x0 - g x0)| := by rw [heq]; ring_nf
      _ ≤ |f x1 - g x1| + |f x0 - g x0| := abs_sub _ _
      _ ≤ 2 * ε := by linarith
  have hsub_sing : ∀ i₀ : ι,
      (∀ k ≠ i₀, ∀ x : ι → Bool,
        g (Function.update x k true) = g (Function.update x k false)) →
      (Finset.univ.filter fun i : ι ↦ ¬ |cVec i| ≤ 2 * ε).card ≤ 1 := fun i₀ hi₀ ↦ by
    refine (Finset.card_le_card (t := {i₀}) fun k hk ↦ ?_).trans (Finset.card_singleton i₀).le
    rw [Finset.mem_singleton]
    by_contra hki
    exact (Finset.mem_filter.mp hk).2 (hbound k (hi₀ k hki))
  rw [isCubeDictatorOrConst01_iff] at hg
  rcases hg with hg0 | hg1 | ⟨i₀, hi₀ | hi₀⟩
  · have hcard0 : (Finset.univ.filter fun i : ι ↦ ¬ |cVec i| ≤ 2 * ε) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ hk (hbound k fun x ↦ by simp [hg0])
    rw [hcard0, Finset.card_empty]; exact Nat.zero_le 1
  · have hcard0 : (Finset.univ.filter fun i : ι ↦ ¬ |cVec i| ≤ 2 * ε) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ hk (hbound k fun x ↦ by simp [hg1])
    rw [hcard0, Finset.card_empty]; exact Nat.zero_le 1
  · exact hsub_sing i₀ fun k hki x ↦ by simp [hi₀, hki.symm]
  · exact hsub_sing i₀ fun k hki x ↦ by simp [hi₀, hki.symm]

private def modeNegOneZeroOne {ι : Type*} [Fintype ι] (v : ι → ℤ) : ℤ :=
  let cm := (Finset.univ.filter fun i : ι ↦ v i = (-1 : ℤ)).card
  let c0 := (Finset.univ.filter fun i : ι ↦ v i = (0 : ℤ)).card
  let c1 := (Finset.univ.filter fun i : ι ↦ v i = (1 : ℤ)).card
  if c0 ≥ cm ∧ c0 ≥ c1 then 0 else if c1 ≥ cm then 1 else -1

private lemma modeNegOneZeroOne_mem {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    modeNegOneZeroOne v = -1 ∨ modeNegOneZeroOne v = 0 ∨ modeNegOneZeroOne v = 1 := by
  dsimp [modeNegOneZeroOne]
  split_ifs <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl]

private lemma card_filter_add_not {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun i ↦ ¬ P i).card = Fintype.card ι := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ((if P i then 1 else 0) + if ¬ P i then 1 else 0)) = ∑ _i : ι, 1 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h]
  rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

private lemma card_ne_mode_le_two_thirds {ι : Type*} [Fintype ι] (v : ι → ℤ)
    (hv : ∀ i : ι, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    ((Finset.univ.filter fun i : ι ↦ v i ≠ modeNegOneZeroOne v).card : ℝ) ≤
      (2 / 3 : ℝ) * (Fintype.card ι : ℝ) := by
  classical
  let Sm := Finset.univ.filter fun i : ι ↦ v i = (-1 : ℤ)
  let S0 := Finset.univ.filter fun i : ι ↦ v i = (0 : ℤ)
  let S1 := Finset.univ.filter fun i : ι ↦ v i = (1 : ℤ)
  have hunion : Finset.univ = Sm ∪ (S0 ∪ S1) := by
    ext i
    simp only [Sm, S0, S1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases hv i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hle : Fintype.card ι ≤ Sm.card + S0.card + S1.card := by
    rw [← Finset.card_univ, hunion]
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left (Finset.card_union_le _ _) _).trans_eq (by omega))
  have hmode : Fintype.card ι ≤
      3 * (Finset.univ.filter fun i : ι ↦ v i = modeNegOneZeroOne v).card := by
    by_cases h0 : S0.card ≥ Sm.card ∧ S0.card ≥ S1.card
    · have hm : modeNegOneZeroOne v = 0 := by simp [modeNegOneZeroOne, Sm, S0, S1, h0]
      rw [hm]; change Fintype.card ι ≤ 3 * S0.card; omega
    · by_cases h1 : S1.card ≥ Sm.card
      · have hm : modeNegOneZeroOne v = 1 := by simp [modeNegOneZeroOne, Sm, S0, S1, h0, h1]
        rw [hm]; change Fintype.card ι ≤ 3 * S1.card; omega
      · have hm : modeNegOneZeroOne v = -1 := by simp [modeNegOneZeroOne, Sm, S0, S1, h0, h1]
        rw [hm]; change Fintype.card ι ≤ 3 * Sm.card; omega
  have hpart := card_filter_add_not (fun i : ι ↦ v i = modeNegOneZeroOne v)
  have hmodeR : (Fintype.card ι : ℝ) ≤
      3 * ((Finset.univ.filter fun i : ι ↦ v i = modeNegOneZeroOne v).card : ℝ) := by
    exact_mod_cast hmode
  have hpartR : ((Finset.univ.filter fun i : ι ↦ v i = modeNegOneZeroOne v).card : ℝ) +
      ((Finset.univ.filter fun i : ι ↦ v i ≠ modeNegOneZeroOne v).card : ℝ) =
      (Fintype.card ι : ℝ) := by exact_mod_cast hpart
  linarith

private lemma card_ne_zero_ge_half_of_mode_ne_zero {ι : Type*} [Fintype ι]
    (v : ι → ℤ) (hne : modeNegOneZeroOne v ≠ 0) :
    (Fintype.card ι : ℝ) / 2 ≤ ((Finset.univ.filter fun i : ι ↦ v i ≠ 0).card : ℝ) := by
  let cm := (Finset.univ.filter fun i : ι ↦ v i = (-1 : ℤ)).card
  let c0 := (Finset.univ.filter fun i : ι ↦ v i = (0 : ℤ)).card
  let c1 := (Finset.univ.filter fun i : ι ↦ v i = (1 : ℤ)).card
  have hzero_le : c0 ≤ (Finset.univ.filter fun i : ι ↦ v i = modeNegOneZeroOne v).card := by
    by_cases h0 : c0 ≥ cm ∧ c0 ≥ c1
    · have hm : modeNegOneZeroOne v = 0 := by simp [modeNegOneZeroOne, cm, c0, c1, h0]
      exact absurd hm hne
    · by_cases h1 : c1 ≥ cm
      · have hm : modeNegOneZeroOne v = 1 := by simp [modeNegOneZeroOne, cm, c0, c1, h0, h1]
        rw [hm]; change c0 ≤ c1; omega
      · have hm : modeNegOneZeroOne v = -1 := by simp [modeNegOneZeroOne, cm, c0, c1, h0, h1]
        rw [hm]; change c0 ≤ cm; omega
  have hsub : (Finset.univ.filter fun i : ι ↦ v i = modeNegOneZeroOne v) ⊆
      Finset.univ.filter fun i : ι ↦ v i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.symm ▸ hne
  have hpart := card_filter_add_not (fun i : ι ↦ v i = (0 : ℤ))
  have hle : Fintype.card ι ≤ 2 * (Finset.univ.filter fun i : ι ↦ v i ≠ 0).card := by
    have hc : (Finset.univ.filter fun i : ι ↦ v i = modeNegOneZeroOne v).card ≤
        (Finset.univ.filter fun i : ι ↦ v i ≠ 0).card := Finset.card_le_card hsub
    change c0 + (Finset.univ.filter fun i : ι ↦ v i ≠ 0).card = Fintype.card ι at hpart
    omega
  have hleR : (Fintype.card ι : ℝ) ≤
      2 * ((Finset.univ.filter fun i : ι ↦ v i ≠ 0).card : ℝ) := by exact_mod_cast hle
  linarith

end LinfHelpers

/-! ### Section 4.2–4.3: Sparse and Sporadic $L_\infty$ Representations -/

section LinfSparseAndSporadic

/-- **Lemma 4.2 (Filmus)**: any linear function $f : \mathrm{Perm}(\mathrm{Fin}\,n) \to
\mathbb{R}$ ($n \ge 1$) satisfying $\mathrm{dist}(f(\pi), \{0, 1\}) \le \varepsilon < 1 / 4$
everywhere admits a representation $f(\pi) = d + \sum_{i, j} d_{i, j} x_{i, j}(\pi)$ with
$\mathrm{dist}(d_{i, j}, \{0, \pm 1\}) \le 2\varepsilon$ for all $i, j$ and at most $3n$ entries
satisfying $|d_{i, j}| > 2\varepsilon$. -/
theorem lem_linf_sparse {n : ℕ} [NeZero n] {f : Equiv.Perm (Fin n) → ℝ} {ε : ℝ}
    (hl : IsPermLinear f) (hdist : IsCloseToBooleanLinf ε f) (hε : ε < 1 / 4) :
    ∃ (d : ℝ) (dMat : Fin n → Fin n → ℝ),
      (∀ i j : Fin n, distZeroOneNegOne (dMat i j) ≤ 2 * ε) ∧
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ |dMat p.1 p.2| ≤ 2 * ε).card : ℝ) ≤
        3 * (n : ℝ) ∧
      (∀ π : Equiv.Perm (Fin n),
        f π = d + ∑ i : Fin n, ∑ j : Fin n, dMat i j * permCoord i j π) := by
  classical
  have hε0 : 0 ≤ ε := hdist.nonneg
  have hdist' : ∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε :=
    isCloseToBooleanLinf_iff.mp hdist
  obtain ⟨c, hc⟩ := isPermLinear_iff.mp hl
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by have := NeZero.pos n; omega
    subst hn_eq
    refine ⟨c 0 0, fun _ _ ↦ 0, fun _ _ ↦ by simpa using hε0, ?_, fun π ↦ ?_⟩
    · have hempty : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦ ¬ |(0 : ℝ)| ≤ 2 * ε) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h (by simpa using hε0)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      linarith
    · rw [hc π, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      have hπ0 : π 0 = 0 := Fin.fin_one_eq_zero (π 0)
      simp [permCoord_of_eq hπ0]
  · have hd_rect : ∀ i₁ i₂ j₁ j₂ : Fin n,
        distZeroOneNegOne (rectMinor c i₁ i₂ j₁ j₂) ≤ 2 * ε := fun i₁ i₂ j₁ j₂ ↦ by
      by_cases hi : i₁ = i₂
      · subst hi; simp [hε0]
      · by_cases hj : j₁ = j₂
        · subst hj; simp [hε0]
        · obtain ⟨α, hα1, hα2⟩ := exists_perm_two i₁ i₂ j₁ j₂ hi hj
          have hsub := swap_sub_eq_rectMinor 0 c (fun π ↦ (hc π).trans (zero_add _).symm) α hi
          rw [hα1, hα2] at hsub
          rw [← hsub]
          exact distZeroOneNegOne_sub_of_distZeroOne_le (hdist' α)
            (hdist' ((Equiv.swap i₁ i₂).trans α))
    let w : Fin n → Fin n → Fin n → Fin n → ℝ :=
      fun i₁ i₂ j₁ j₂ ↦ if ¬ |rectMinor c i₁ i₂ j₁ j₂| ≤ 2 * ε then 1 else 0
    have hslot_le : ∀ a b : Equiv.Perm (Fin n),
        (∑ t : Fin (n / 2),
          w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) ≤ 1 := fun a b ↦ by
      let cVec : Fin (n / 2) → ℝ := fun t ↦
        rectMinor c (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)
      have hcube : ∀ x : Fin (n / 2) → Bool,
          distZeroOne (cubeEmbedOffset c a b + ∑ t : Fin (n / 2), cVec t * cubeCoord01 t x) ≤
            ε := fun x ↦ by
        rw [← linear_comp_cubeEmbed c a b x, ← hc (cubeEmbed a b x)]
        exact hdist' (cubeEmbed a b x)
      have hcard1 := cube_linf_coeff_sparse (cubeEmbedOffset c a b) cVec hcube hε
      have hsum_eq : (∑ t : Fin (n / 2),
          w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
            (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)) =
          ((Finset.univ.filter fun t : Fin (n / 2) ↦ ¬ |cVec t| ≤ 2 * ε).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp [w, cVec]; split_ifs <;> norm_num
      rw [hsum_eq]
      exact_mod_cast hcard1
    have hexp_le : symExpect (fun a ↦ symExpect (fun b ↦ ∑ t : Fin (n / 2),
        w (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
          (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩))) ≤ 1 :=
      (symExpect_mono fun a ↦ (symExpect_mono fun b ↦ hslot_le a b).trans_eq
        (symExpect_const 1)).trans_eq (symExpect_const 1)
    rw [symExpect_sum_pair_slots hn2 w] at hexp_le
    have hthird : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
      have h3 : n ≤ 3 * (n / 2) := by omega
      have h3R : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hndiv_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by linarith
    have hden_le : ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have hle : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hn_pos.le hnm1_pos.le]
    have hsum_nn : 0 ≤ ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂ := by
      refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
      dsimp [w]; split_ifs <;> norm_num
    have hsum_le : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) ≤ 3 * (n : ℝ) ^ 3 := by
      have h1 : ((n / 2 : ℕ) : ℝ) * (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) ≤
          ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by
        have hden2 : 0 < ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 := by positivity
        rw [div_mul_eq_mul_div] at hexp_le
        exact (div_le_one hden2).mp hexp_le
      have h2 : ((n : ℝ) / 3) * (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) ≤ (n : ℝ) ^ 4 := by
        exact (mul_le_mul_of_nonneg_right hthird hsum_nn).trans (h1.trans hden_le)
      nlinarith
    have hpig : ∃ i₁ j₁ : Fin n,
        (∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) ≤
          3 * (n : ℝ) := by
      by_contra hno
      push Not at hno
      have hgt : 3 * (n : ℝ) ^ 3 < ∑ i₁ : Fin n, ∑ j₁ : Fin n,
          ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂ := by
        have hsum3 : (∑ _i₁ : Fin n, ∑ _j₁ : Fin n, 3 * (n : ℝ)) = 3 * (n : ℝ) ^ 3 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
        rw [← hsum3]
        refine Finset.sum_lt_sum (fun i₁ _ ↦ Finset.sum_le_sum fun j₁ _ ↦ (hno i₁ j₁).le)
          ⟨0, Finset.mem_univ 0, Finset.sum_lt_sum (fun j₁ _ ↦ (hno 0 j₁).le)
            ⟨0, Finset.mem_univ 0, hno 0 0⟩⟩
      have hswap : (∑ i₁ : Fin n, ∑ j₁ : Fin n,
          ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂) =
          ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
            ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂ := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        exact Finset.sum_comm
      linarith
    obtain ⟨i₁, j₁, hij⟩ := hpig
    refine ⟨-(n : ℝ) * c i₁ j₁ + (∑ j : Fin n, c i₁ j) + (∑ i : Fin n, c i j₁),
      fun i j ↦ rectMinor c i₁ i j₁ j, fun i j ↦ hd_rect i₁ i j₁ j, ?_, fun π ↦ ?_⟩
    · have hw_self_row : ∀ j : Fin n, w i₁ i₁ j₁ j = 0 := fun j ↦ by
        simp [w, abs_zero, hε0]
      have hw_self_col : ∀ i : Fin n, w i₁ i j₁ j₁ = 0 := fun i ↦ by
        simp [w, abs_zero, hε0]
      have hfull : (∑ i : Fin n, ∑ j : Fin n, w i₁ i j₁ j) =
          ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ ∈ Finset.univ.erase j₁, w i₁ i₂ j₁ j₂ := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin n, w i₁ i j₁ j)
            (Finset.mem_univ i₁)]
        simp_rw [hw_self_row, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w i₁ i₂ j₁ j) (Finset.mem_univ j₁),
          hw_self_col, zero_add]
      have hcard_eq : ((Finset.univ.filter fun p : Fin n × Fin n ↦
            ¬ |rectMinor c i₁ p.1 j₁ p.2| ≤ 2 * ε).card : ℝ) =
          ∑ i : Fin n, ∑ j : Fin n, w i₁ i j₁ j := by
        rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w]; split_ifs <;> norm_num
      rw [hcard_eq, hfull]
      exact hij
    · rw [hc π]
      exact sum_permCoord_eq_pivot_rectMinor c i₁ j₁ π

/-- **Lemma 4.3 (Filmus)**: for $n \ge 72$, any linear function $f$ satisfying
$\mathrm{dist}(f(\pi), \{0, 1\}) \le \varepsilon < 1 / 4$ everywhere can be written as
$f(\pi) = e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$ where each $e_{i, j}$ is $2\varepsilon$-close
to an integer $E_{i, j} \in [-3, 3]$, at most $15 n$ entries have $E_{i, j} \neq 0$, and every
row and every column contains at least $n / 4$ entries with $E_{i, j} = 0$. -/
theorem lem_linf_sporadic {n : ℕ} (hn : 72 ≤ n) {f : Equiv.Perm (Fin n) → ℝ} {ε : ℝ}
    (hl : IsPermLinear f) (hdist : IsCloseToBooleanLinf ε f) (hε : ε < 1 / 4) :
    ∃ (e : ℝ) (eMat : Fin n → Fin n → ℝ),
      (∀ i j : Fin n, |eMat i j - (roundInt (eMat i j) : ℝ)| ≤ 2 * ε) ∧
      (∀ i j : Fin n, -3 ≤ roundInt (eMat i j) ∧ roundInt (eMat i j) ≤ 3) ∧
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ roundInt (eMat p.1 p.2) ≠ 0).card : ℝ) ≤
        15 * (n : ℝ) ∧
      (∀ i : Fin n, (n : ℝ) / 4 ≤
        ((Finset.univ.filter fun j : Fin n ↦ roundInt (eMat i j) = 0).card : ℝ)) ∧
      (∀ j : Fin n, (n : ℝ) / 4 ≤
        ((Finset.univ.filter fun i : Fin n ↦ roundInt (eMat i j) = 0).card : ℝ)) ∧
      (∀ π : Equiv.Perm (Fin n),
        f π = e + ∑ i : Fin n, ∑ j : Fin n, eMat i j * permCoord i j π) := by
  classical
  have hn_nz : NeZero n := ⟨by omega⟩
  obtain ⟨d, dMat, hd_dist, hd_sparse, hd_rep⟩ :=
    @lem_linf_sparse n hn_nz f ε hl hdist hε
  let DMat : Fin n → Fin n → ℤ := fun i j ↦ roundZeroOneNegOne (dMat i j)
  have hD_mem : ∀ i j : Fin n, DMat i j = -1 ∨ DMat i j = 0 ∨ DMat i j = 1 := fun i j ↦
    roundZeroOneNegOne_mem (dMat i j)
  have hD_err : ∀ i j : Fin n, |dMat i j - (DMat i j : ℝ)| ≤ 2 * ε := fun i j ↦
    (abs_sub_roundZeroOneNegOne (dMat i j)).trans_le (hd_dist i j)
  have hD_nz : ∀ i j : Fin n, DMat i j ≠ 0 ↔ ¬ |dMat i j| ≤ 2 * ε := fun i j ↦
    not_congr (roundZeroOneNegOne_eq_zero_iff_of_dist_le hε (hd_dist i j))
  have hD_card : ((Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0).card : ℝ) ≤
      3 * (n : ℝ) := by
    rwa [show (Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ |dMat p.1 p.2| ≤ 2 * ε from by
      ext p; simp [hD_nz p.1 p.2]]
  let α : Fin n → ℤ := fun i ↦ modeNegOneZeroOne (fun j ↦ DMat i j)
  let β : Fin n → ℤ := fun j ↦ modeNegOneZeroOne (fun i ↦ DMat i j)
  have hα_mem : ∀ i, α i = -1 ∨ α i = 0 ∨ α i = 1 := fun i ↦ modeNegOneZeroOne_mem _
  have hβ_mem : ∀ j, β j = -1 ∨ β j = 0 ∨ β j = 1 := fun j ↦ modeNegOneZeroOne_mem _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (72 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hα_nz_card : ((Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card : ℝ) ≤ 6 := by
    have hsum_rows : (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ α i ≠ 0,
        ((Finset.univ.filter fun j : Fin n ↦ DMat i j ≠ 0).card : ℝ)) ≤
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0).card : ℝ) := by
      have hsub : (∑ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ DMat i j ≠ 0).card) =
          (Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0).card := by
        conv_rhs => rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
      rw [← hsub, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Nat.cast_nonneg _
    have hrow_ge : ∀ i ∈ Finset.univ.filter fun i : Fin n ↦ α i ≠ 0,
        (n : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin n ↦ DMat i j ≠ 0).card : ℝ) := by
      intro i hi
      simpa only [Fintype.card_fin] using
        card_ne_zero_ge_half_of_mode_ne_zero (fun j ↦ DMat i j) (Finset.mem_filter.mp hi).2
    have hprod : ((Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card : ℝ) * ((n : ℝ) / 2) ≤
        3 * (n : ℝ) := by
      calc ((Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card : ℝ) * ((n : ℝ) / 2)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0), ((n : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ α i ≠ 0),
            ((Finset.univ.filter fun j : Fin n ↦ DMat i j ≠ 0).card : ℝ) :=
            Finset.sum_le_sum hrow_ge
        _ ≤ 3 * (n : ℝ) := hsum_rows.trans hD_card
    nlinarith
  have hβ_nz_card : ((Finset.univ.filter fun j : Fin n ↦ β j ≠ 0).card : ℝ) ≤ 6 := by
    have hsum_cols : (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ β j ≠ 0,
        ((Finset.univ.filter fun i : Fin n ↦ DMat i j ≠ 0).card : ℝ)) ≤
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0).card : ℝ) := by
      have hsub : (∑ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ DMat i j ≠ 0).card) =
          (Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0).card := by
        conv_rhs => rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.card_filter _ _
      rw [← hsub, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Nat.cast_nonneg _
    have hcol_ge : ∀ j ∈ Finset.univ.filter fun j : Fin n ↦ β j ≠ 0,
        (n : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin n ↦ DMat i j ≠ 0).card : ℝ) := by
      intro j hj
      simpa only [Fintype.card_fin] using
        card_ne_zero_ge_half_of_mode_ne_zero (fun i ↦ DMat i j) (Finset.mem_filter.mp hj).2
    have hprod : ((Finset.univ.filter fun j : Fin n ↦ β j ≠ 0).card : ℝ) * ((n : ℝ) / 2) ≤
        3 * (n : ℝ) := by
      calc ((Finset.univ.filter fun j : Fin n ↦ β j ≠ 0).card : ℝ) * ((n : ℝ) / 2)
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ β j ≠ 0), ((n : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ β j ≠ 0),
            ((Finset.univ.filter fun i : Fin n ↦ DMat i j ≠ 0).card : ℝ) :=
            Finset.sum_le_sum hcol_ge
        _ ≤ 3 * (n : ℝ) := hsum_cols.trans hD_card
    nlinarith
  let e : ℝ := d + (∑ i : Fin n, (α i : ℝ)) + (∑ j : Fin n, (β j : ℝ))
  let eMat : Fin n → Fin n → ℝ := fun i j ↦ dMat i j - (α i : ℝ) - (β j : ℝ)
  have hround_e : ∀ i j : Fin n, roundInt (eMat i j) = DMat i j - α i - β j := fun i j ↦ by
    refine eq_roundInt_of_abs_sub_lt_half ?_
    have heq : eMat i j - ((DMat i j - α i - β j : ℤ) : ℝ) = dMat i j - (DMat i j : ℝ) := by
      dsimp [eMat]; push_cast; ring
    rw [heq]
    exact (hD_err i j).trans_lt (by linarith)
  refine ⟨e, eMat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hround_e i j]
    have heq : eMat i j - ((DMat i j - α i - β j : ℤ) : ℝ) = dMat i j - (DMat i j : ℝ) := by
      dsimp [eMat]; push_cast; ring
    rw [heq]; exact hD_err i j
  · intro i j
    rw [hround_e i j]
    rcases hD_mem i j with hD | hD | hD <;>
      rcases hα_mem i with ha | ha | ha <;>
      rcases hβ_mem j with hb | hb | hb <;>
      simp [hD, ha, hb]
  · let S_D := Finset.univ.filter fun p : Fin n × Fin n ↦ DMat p.1 p.2 ≠ 0
    let S_α := (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0) ×ˢ (Finset.univ : Finset (Fin n))
    let S_β := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter fun j : Fin n ↦ β j ≠ 0)
    have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ roundInt (eMat p.1 p.2) ≠ 0) ⊆
        S_D ∪ (S_α ∪ S_β) := by
      intro ⟨i, j⟩ hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [hround_e i j] at hp'
      by_cases hD0 : DMat i j = 0 <;> by_cases ha0 : α i = 0 <;> by_cases hb0 : β j = 0
      · exfalso; apply hp'; simp [hD0, ha0, hb0]
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_product.mpr
            ⟨Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb0⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩, Finset.mem_univ j⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩, Finset.mem_univ j⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0⟩)
    have hcard_le : ((Finset.univ.filter fun p : Fin n × Fin n ↦
          roundInt (eMat p.1 p.2) ≠ 0).card : ℝ) ≤
        (S_D.card : ℝ) + (S_α.card : ℝ) + (S_β.card : ℝ) := by
      have hnat : (Finset.univ.filter fun p : Fin n × Fin n ↦
            roundInt (eMat p.1 p.2) ≠ 0).card ≤ S_D.card + S_α.card + S_β.card :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans
            ((Nat.add_le_add_left (Finset.card_union_le _ _) _).trans_eq (by omega)))
      exact_mod_cast hnat
    have hSα : (S_α.card : ℝ) ≤ 6 * (n : ℝ) := by
      dsimp [S_α]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hα_nz_card hn_pos.le
    have hSβ : (S_β.card : ℝ) ≤ 6 * (n : ℝ) := by
      dsimp [S_β]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hβ_nz_card hn_pos.le |>.trans_eq (mul_comm _ _)
    linarith
  · intro i
    have hsub : (Finset.univ.filter fun j : Fin n ↦ roundInt (eMat i j) ≠ 0) ⊆
        (Finset.univ.filter fun j : Fin n ↦ DMat i j ≠ α i) ∪
          (Finset.univ.filter fun j : Fin n ↦ β j ≠ 0) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      rw [hround_e i j] at hj'
      by_cases hDa : DMat i j = α i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, fun hb0 ↦ hj' (by simp [hDa, hb0])⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hDa⟩)
    have hnz_le : ((Finset.univ.filter fun j : Fin n ↦ roundInt (eMat i j) ≠ 0).card : ℝ) ≤
        (2 / 3 : ℝ) * (n : ℝ) + 6 := by
      have h1 : ((Finset.univ.filter fun j : Fin n ↦ roundInt (eMat i j) ≠ 0).card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin n ↦ DMat i j ≠ α i).card : ℝ) +
            ((Finset.univ.filter fun j : Fin n ↦ β j ≠ 0).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := card_ne_mode_le_two_thirds (fun j ↦ DMat i j) fun j ↦ hD_mem i j
      rw [Fintype.card_fin] at h2
      dsimp [α] at h1
      linarith
    have hpart : ((Finset.univ.filter fun j : Fin n ↦ roundInt (eMat i j) = 0).card : ℝ) +
        ((Finset.univ.filter fun j : Fin n ↦ roundInt (eMat i j) ≠ 0).card : ℝ) = (n : ℝ) := by
      have hc := card_filter_add_not (fun j : Fin n ↦ roundInt (eMat i j) = 0)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc
    have hn72 : (72 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · intro j
    have hsub : (Finset.univ.filter fun i : Fin n ↦ roundInt (eMat i j) ≠ 0) ⊆
        (Finset.univ.filter fun i : Fin n ↦ DMat i j ≠ β j) ∪
          (Finset.univ.filter fun i : Fin n ↦ α i ≠ 0) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [hround_e i j] at hi'
      by_cases hDb : DMat i j = β j
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, fun ha0 ↦ hi' (by simp [hDb, ha0])⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hDb⟩)
    have hnz_le : ((Finset.univ.filter fun i : Fin n ↦ roundInt (eMat i j) ≠ 0).card : ℝ) ≤
        (2 / 3 : ℝ) * (n : ℝ) + 6 := by
      have h1 : ((Finset.univ.filter fun i : Fin n ↦ roundInt (eMat i j) ≠ 0).card : ℝ) ≤
          ((Finset.univ.filter fun i : Fin n ↦ DMat i j ≠ β j).card : ℝ) +
            ((Finset.univ.filter fun i : Fin n ↦ α i ≠ 0).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := card_ne_mode_le_two_thirds (fun i ↦ DMat i j) fun i ↦ hD_mem i j
      rw [Fintype.card_fin] at h2
      dsimp [β] at h1
      linarith
    have hpart : ((Finset.univ.filter fun i : Fin n ↦ roundInt (eMat i j) = 0).card : ℝ) +
        ((Finset.univ.filter fun i : Fin n ↦ roundInt (eMat i j) ≠ 0).card : ℝ) = (n : ℝ) := by
      have hc := card_filter_add_not (fun i : Fin n ↦ roundInt (eMat i j) = 0)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc
    have hn72 : (72 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · intro π
    rw [hd_rep π]
    have hsum_e : (∑ i : Fin n, ∑ j : Fin n, eMat i j * permCoord i j π) =
        (∑ i : Fin n, ∑ j : Fin n, dMat i j * permCoord i j π) -
          (∑ i : Fin n, (α i : ℝ)) - (∑ j : Fin n, (β j : ℝ)) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, (α i : ℝ) * permCoord i j π) =
          ∑ i : Fin n, (α i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, sum_permCoord_right, mul_one]
      have h2 : (∑ i : Fin n, ∑ j : Fin n, (β j : ℝ) * permCoord i j π) =
          ∑ j : Fin n, (β j : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, sum_permCoord_left, mul_one]
      simp_rw [eMat, sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2]
    dsimp [e]; linarith

end LinfSparseAndSporadic

/-! ### Section 4.4 & Theorem 1.4: Asymptotic and Full $L_\infty$ Dictator Theorems -/

section LinfMain

private lemma isPermDictator_roundZeroOne_of_row_zero {n : ℕ}
    {f : Equiv.Perm (Fin n) → ℝ} {ε : ℝ}
    (hdist : IsCloseToBooleanLinf ε f) (hε : ε < 1 / 40)
    (e : ℝ) (eMat : Fin n → Fin n → ℝ)
    (hrep : ∀ π, f π = e + ∑ i : Fin n, ∑ j : Fin n, eMat i j * permCoord i j π)
    (hclose : ∀ i j : Fin n, |eMat i j - (roundInt (eMat i j) : ℝ)| ≤ 2 * ε)
    (I : Fin n) (hrow : ∀ i j : Fin n, i ≠ I → roundInt (eMat i j) = 0) :
    IsPermDictator (fun π ↦ roundZeroOne (f π)) := by
  classical
  have hdist' : ∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε :=
    isCloseToBooleanLinf_iff.mp hdist
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦ roundZeroOne (f π)
  refine isPermDictator_iff.mpr ⟨isBooleanValued_comp_roundZeroOne f, Or.inl ⟨I, fun π₁ π₂ hπ ↦ ?_⟩⟩
  change g π₁ = g π₂
  refine eq_of_swap_invariant_on (p := fun x : Fin n ↦ x ≠ I) ?_ ?_
  · intro π x y hx hy hxy
    have hswap_eq : π * Equiv.swap x y = (Equiv.swap x y).trans π := rfl
    rw [hswap_eq]
    have hdiff_f := swap_sub_eq_rectMinor e eMat hrep π hxy
    have hdiff_abs : |f π - f ((Equiv.swap x y).trans π)| ≤ 8 * ε := by
      rw [hdiff_f, rectMinor_apply]
      have hx1 := hclose x (π x); rw [hrow x (π x) hx, Int.cast_zero, sub_zero] at hx1
      have hy2 := hclose y (π y); rw [hrow y (π y) hy, Int.cast_zero, sub_zero] at hy2
      have hx2 := hclose x (π y); rw [hrow x (π y) hx, Int.cast_zero, sub_zero] at hx2
      have hy1 := hclose y (π x); rw [hrow y (π x) hy, Int.cast_zero, sub_zero] at hy1
      calc |eMat x (π x) + eMat y (π y) - eMat x (π y) - eMat y (π x)|
          ≤ |eMat x (π x) + eMat y (π y) - eMat x (π y)| + |eMat y (π x)| := abs_sub _ _
        _ ≤ |eMat x (π x) + eMat y (π y)| + |eMat x (π y)| + |eMat y (π x)| := by
            linarith [abs_sub (eMat x (π x) + eMat y (π y)) (eMat x (π y))]
        _ ≤ |eMat x (π x)| + |eMat y (π y)| + |eMat x (π y)| + |eMat y (π x)| := by
            linarith [abs_add_le (eMat x (π x)) (eMat y (π y))]
        _ ≤ 8 * ε := by linarith
    by_contra hne
    have hg1 : |f π - g π| ≤ ε := (abs_sub_roundZeroOne (f π)).trans_le (hdist' π)
    have hg2 : |f ((Equiv.swap x y).trans π) - g ((Equiv.swap x y).trans π)| ≤ ε :=
      (abs_sub_roundZeroOne (f ((Equiv.swap x y).trans π))).trans_le
        (hdist' ((Equiv.swap x y).trans π))
    have h1 : 1 ≤ |g ((Equiv.swap x y).trans π) - g π| := by
      rcases roundZeroOne_mem (f ((Equiv.swap x y).trans π)) with u | u <;>
        rcases roundZeroOne_mem (f π) with v | v
      · exact absurd (u.trans v.symm) hne
      · dsimp [g]; rw [u, v]; norm_num
      · dsimp [g]; rw [u, v]; norm_num
      · exact absurd (u.trans v.symm) hne
    have htri : |g ((Equiv.swap x y).trans π) - g π| ≤ 10 * ε := by
      let a := g ((Equiv.swap x y).trans π) - f ((Equiv.swap x y).trans π)
      let b := f ((Equiv.swap x y).trans π) - f π
      let c := f π - g π
      have h12 := abs_add_le a b
      have h3 := abs_add_le (a + b) c
      have habc : g ((Equiv.swap x y).trans π) - g π = a + b + c := by dsimp [a, b, c]; ring
      have ha : |a| ≤ ε := by dsimp [a]; rw [abs_sub_comm]; exact hg2
      have hb : |b| ≤ 8 * ε := by dsimp [b]; rw [abs_sub_comm]; exact hdiff_abs
      rw [habc]; linarith
    linarith
  · intro x hx
    rw [not_not.mp hx]; exact hπ

private lemma neg_one_zero_one_pair_zero {a b : ℤ}
    (_ha : a = -1 ∨ a = 0 ∨ a = 1) (_hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hp : a + b = -1 ∨ a + b = 0 ∨ a + b = 1)
    (hm : a - b = -1 ∨ a - b = 0 ∨ a - b = 1) : a = 0 ∨ b = 0 := by omega

private lemma row_or_col_of_pairwise_mat {n : ℕ} [NeZero n] (P : Fin n → Fin n → Prop)
    (hp : ∀ i₁ j₁ i₃ j₃ : Fin n, P i₁ j₁ → P i₃ j₃ → i₁ = i₃ ∨ j₁ = j₃) :
    (∃ I : Fin n, ∀ i j : Fin n, i ≠ I → ¬ P i j) ∨
      (∃ J : Fin n, ∀ i j : Fin n, j ≠ J → ¬ P i j) := by
  by_contra h
  push Not at h
  obtain ⟨hrows, hcols⟩ := h
  by_cases hex : ∃ i₁ j₁ : Fin n, P i₁ j₁
  · obtain ⟨i₁, j₁, hp1⟩ := hex
    obtain ⟨i₂, j₂, hi21, hp2⟩ := hrows i₁
    obtain ⟨i₃, j₃, hj31, hp3⟩ := hcols j₁
    have hj21 : j₂ = j₁ := ((hp i₁ j₁ i₂ j₂ hp1 hp2).resolve_left hi21.symm).symm
    have hi31 : i₃ = i₁ := ((hp i₁ j₁ i₃ j₃ hp1 hp3).resolve_right hj31.symm).symm
    have hcontra := hp i₂ j₂ i₃ j₃ hp2 hp3
    rw [hj21, hi31] at hcontra
    exact hcontra.elim hi21 hj31.symm
  · push Not at hex
    exact let ⟨i, j, _, hpij⟩ := hrows 0; hex i j hpij

/-- **Lemma 4.4 (Filmus)**: for $n \ge 25000$ and $\varepsilon < 1 / 40$, if $f$ is linear and
$\mathrm{dist}(f(\pi), \{0, 1\}) \le \varepsilon$ everywhere, then
$g(\pi) = \mathrm{round}(f(\pi), \{0, 1\})$ is a permutation dictator. -/
theorem lem_linf_sum_of_cosets {n : ℕ} (hn : 25000 ≤ n) {f : Equiv.Perm (Fin n) → ℝ}
    {ε : ℝ} (hl : IsPermLinear f) (hdist : IsCloseToBooleanLinf ε f) (hε : ε < 1 / 40) :
    IsPermDictator (fun π ↦ roundZeroOne (f π)) := by
  classical
  have hn_nz : NeZero n := ⟨by omega⟩
  have hε0 : 0 ≤ ε := hdist.nonneg
  have hdist' : ∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε :=
    isCloseToBooleanLinf_iff.mp hdist
  obtain ⟨e, eMat, hclose, _hbnd, hsparse, hrow0, hcol0, hrep⟩ :=
    lem_linf_sporadic (by omega) hl hdist (by linarith)
  let EMat : Fin n → Fin n → ℤ := fun i j ↦ roundInt (eMat i j)
  let rectInt : Fin n → Fin n → Fin n → Fin n → ℤ :=
    fun i₁ i₂ j₁ j₂ ↦ EMat i₁ j₁ + EMat i₂ j₂ - EMat i₁ j₂ - EMat i₂ j₁
  have hrect_err : ∀ i₁ i₂ j₁ j₂ : Fin n,
      |rectMinor eMat i₁ i₂ j₁ j₂ - (rectInt i₁ i₂ j₁ j₂ : ℝ)| ≤ 8 * ε := fun i₁ i₂ j₁ j₂ ↦ by
    have heq : rectMinor eMat i₁ i₂ j₁ j₂ - (rectInt i₁ i₂ j₁ j₂ : ℝ) =
        (eMat i₁ j₁ - (EMat i₁ j₁ : ℝ)) + (eMat i₂ j₂ - (EMat i₂ j₂ : ℝ)) -
          (eMat i₁ j₂ - (EMat i₁ j₂ : ℝ)) - (eMat i₂ j₁ - (EMat i₂ j₁ : ℝ)) := by
      rw [rectMinor_apply]; dsimp [rectInt]; push_cast; ring
    rw [heq]
    calc |(eMat i₁ j₁ - EMat i₁ j₁) + (eMat i₂ j₂ - EMat i₂ j₂) -
            (eMat i₁ j₂ - EMat i₁ j₂) - (eMat i₂ j₁ - EMat i₂ j₁)|
        ≤ |(eMat i₁ j₁ - EMat i₁ j₁) + (eMat i₂ j₂ - EMat i₂ j₂) -
            (eMat i₁ j₂ - EMat i₁ j₂)| + |eMat i₂ j₁ - EMat i₂ j₁| := abs_sub _ _
      _ ≤ |eMat i₁ j₁ - EMat i₁ j₁| + |eMat i₂ j₂ - EMat i₂ j₂| +
            |eMat i₁ j₂ - EMat i₁ j₂| + |eMat i₂ j₁ - EMat i₂ j₁| := by
          linarith [abs_sub (eMat i₁ j₁ - EMat i₁ j₁ + (eMat i₂ j₂ - EMat i₂ j₂))
            (eMat i₁ j₂ - EMat i₁ j₂),
            abs_add_le (eMat i₁ j₁ - EMat i₁ j₁) (eMat i₂ j₂ - EMat i₂ j₂)]
      _ ≤ 8 * ε := by linarith [hclose i₁ j₁, hclose i₂ j₂, hclose i₁ j₂, hclose i₂ j₁]
  have hrect_mem : ∀ i₁ i₂ j₁ j₂ : Fin n,
      rectInt i₁ i₂ j₁ j₂ = -1 ∨ rectInt i₁ i₂ j₁ j₂ = 0 ∨ rectInt i₁ i₂ j₁ j₂ = 1 := by
    intro i₁ i₂ j₁ j₂
    by_cases hi : i₁ = i₂
    · subst hi; simp [rectInt]
    · by_cases hj : j₁ = j₂
      · subst hj; simp [rectInt]
      · obtain ⟨α, hα1, hα2⟩ := exists_perm_two i₁ i₂ j₁ j₂ hi hj
        have hsub := swap_sub_eq_rectMinor e eMat hrep α hi
        rw [hα1, hα2] at hsub
        have hd1 : distZeroOneNegOne (rectMinor eMat i₁ i₂ j₁ j₂) ≤ 2 * ε := by
          rw [← hsub]
          exact distZeroOneNegOne_sub_of_distZeroOne_le (hdist' α)
            (hdist' ((Equiv.swap i₁ i₂).trans α))
        have hd2 : distZeroOneNegOne (rectInt i₁ i₂ j₁ j₂ : ℝ) ≤ 10 * ε := by
          refine (distZeroOneNegOne_le_add_abs_sub _ (rectMinor eMat i₁ i₂ j₁ j₂)).trans ?_
          rw [abs_sub_comm]
          linarith [hrect_err i₁ i₂ j₁ j₂]
        have hd_lt : distZeroOneNegOne (rectInt i₁ i₂ j₁ j₂ : ℝ) < 1 / 2 :=
          hd2.trans_lt (by linarith)
        rw [distZeroOneNegOne_def, min_lt_iff, min_lt_iff] at hd_lt
        rcases hd_lt with h0 | h1 | hm1
        · exact Or.inr (Or.inl (by
            have : (|(rectInt i₁ i₂ j₁ j₂ : ℝ)|) < 1 / 2 := h0
            have hlt : -1 < rectInt i₁ i₂ j₁ j₂ ∧ rectInt i₁ i₂ j₁ j₂ < 1 := by
              obtain ⟨ha, hb⟩ := abs_lt.mp this
              exact ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < rectInt i₁ i₂ j₁ j₂),
                by exact_mod_cast (by linarith : (rectInt i₁ i₂ j₁ j₂ : ℝ) < 1)⟩
            omega))
        · exact Or.inr (Or.inr (by
            have hlt : 0 < rectInt i₁ i₂ j₁ j₂ ∧ rectInt i₁ i₂ j₁ j₂ < 2 := by
              obtain ⟨ha, hb⟩ := abs_lt.mp h1
              exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) < rectInt i₁ i₂ j₁ j₂),
                by exact_mod_cast (by linarith : (rectInt i₁ i₂ j₁ j₂ : ℝ) < 2)⟩
            omega))
        · exact Or.inl (by
            have hlt : -2 < rectInt i₁ i₂ j₁ j₂ ∧ rectInt i₁ i₂ j₁ j₂ < 0 := by
              obtain ⟨ha, hb⟩ := abs_lt.mp hm1
              exact ⟨by exact_mod_cast (by linarith : (-2 : ℝ) < rectInt i₁ i₂ j₁ j₂),
                by exact_mod_cast (by linarith : (rectInt i₁ i₂ j₁ j₂ : ℝ) < 0)⟩
            omega)
  have hcompat_zero : ∀ i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Fin n,
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
      j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ → j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ →
      rectInt i₁ i₂ j₁ j₂ = 0 ∨ rectInt i₃ i₄ j₃ j₄ = 0 := by
    intro i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ h12 h13 h14 h23 h24 h34 k12 k13 k14 k23 k24 k34
    have hsum_mem : ∀ (j₃' j₄' : Fin n),
        j₁ ≠ j₃' → j₁ ≠ j₄' → j₂ ≠ j₃' → j₂ ≠ j₄' → j₃' ≠ j₄' →
        rectInt i₁ i₂ j₁ j₂ + rectInt i₃ i₄ j₃' j₄' = -1 ∨
        rectInt i₁ i₂ j₁ j₂ + rectInt i₃ i₄ j₃' j₄' = 0 ∨
        rectInt i₁ i₂ j₁ j₂ + rectInt i₃ i₄ j₃' j₄' = 1 :=
      fun j₃' j₄' m13 m14 m23 m24 m34 ↦ by
      obtain ⟨α, ha1, ha2, ha3, ha4⟩ :=
        exists_perm_four i₁ i₂ i₃ i₄ j₁ j₂ j₃' j₄' h12 h13 h14 h23 h24 h34 k12 m13 m14 m23 m24 m34
      have hsub := two_swap_sub_eq_rectMinor e eMat hrep α h12 h13 h14 h23 h24 h34
      rw [ha1, ha2, ha3, ha4] at hsub
      have hd1 : distZeroOneNegOne (rectMinor eMat i₁ i₂ j₁ j₂ +
          rectMinor eMat i₃ i₄ j₃' j₄') ≤ 2 * ε := by
        rw [← hsub]
        exact distZeroOneNegOne_sub_of_distZeroOne_le (hdist' α)
          (hdist' (((Equiv.swap i₁ i₂).trans (Equiv.swap i₃ i₄)).trans α))
      have hd2 : distZeroOneNegOne ((rectInt i₁ i₂ j₁ j₂ + rectInt i₃ i₄ j₃' j₄' : ℤ) : ℝ) ≤
          18 * ε := by
        refine (distZeroOneNegOne_le_add_abs_sub _
          (rectMinor eMat i₁ i₂ j₁ j₂ + rectMinor eMat i₃ i₄ j₃' j₄')).trans ?_
        have herr : |(rectInt i₁ i₂ j₁ j₂ + rectInt i₃ i₄ j₃' j₄' : ℤ) -
            (rectMinor eMat i₁ i₂ j₁ j₂ + rectMinor eMat i₃ i₄ j₃' j₄')| ≤ 16 * ε := by
          push_cast
          calc |((rectInt i₁ i₂ j₁ j₂ : ℝ) + rectInt i₃ i₄ j₃' j₄') -
                  (rectMinor eMat i₁ i₂ j₁ j₂ + rectMinor eMat i₃ i₄ j₃' j₄')|
              = |(rectInt i₁ i₂ j₁ j₂ - rectMinor eMat i₁ i₂ j₁ j₂) +
                  (rectInt i₃ i₄ j₃' j₄' - rectMinor eMat i₃ i₄ j₃' j₄')| := by ring_nf
            _ ≤ |rectInt i₁ i₂ j₁ j₂ - rectMinor eMat i₁ i₂ j₁ j₂| +
                  |rectInt i₃ i₄ j₃' j₄' - rectMinor eMat i₃ i₄ j₃' j₄'| := abs_add_le _ _
            _ ≤ 16 * ε := by
                rw [abs_sub_comm (rectInt _ _ _ _ : ℝ), abs_sub_comm (rectInt _ _ _ _ : ℝ)]
                linarith [hrect_err i₁ i₂ j₁ j₂, hrect_err i₃ i₄ j₃' j₄']
        linarith
      let z := rectInt i₁ i₂ j₁ j₂ + rectInt i₃ i₄ j₃' j₄'
      have hd_lt : distZeroOneNegOne (z : ℝ) < 1 / 2 := hd2.trans_lt (by linarith)
      rw [distZeroOneNegOne_def, min_lt_iff, min_lt_iff] at hd_lt
      rcases hd_lt with h0 | h1 | hm1
      · exact Or.inr (Or.inl (by
          have : -1 < z ∧ z < 1 := by
            obtain ⟨ha, hb⟩ := abs_lt.mp h0
            exact ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z),
              by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
          omega))
      · exact Or.inr (Or.inr (by
          have : 0 < z ∧ z < 2 := by
            obtain ⟨ha, hb⟩ := abs_lt.mp h1
            exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) < z),
              by exact_mod_cast (by linarith : (z : ℝ) < 2)⟩
          omega))
      · exact Or.inl (by
          have : -2 < z ∧ z < 0 := by
            obtain ⟨ha, hb⟩ := abs_lt.mp hm1
            exact ⟨by exact_mod_cast (by linarith : (-2 : ℝ) < z),
              by exact_mod_cast (by linarith : (z : ℝ) < 0)⟩
          omega)
    have hp := hsum_mem j₃ j₄ k13 k14 k23 k24 k34
    have hm := hsum_mem j₄ j₃ k14 k13 k24 k23 k34.symm
    have hneg : rectInt i₃ i₄ j₄ j₃ = -rectInt i₃ i₄ j₃ j₄ := by dsimp [rectInt]; ring
    rw [hneg, ← sub_eq_add_neg] at hm
    exact neg_one_zero_one_pair_zero (hrect_mem i₁ i₂ j₁ j₂) (hrect_mem i₃ i₄ j₃ j₄) hp hm
  have hsingle_witness : ∀ i₁ j₁ : Fin n, EMat i₁ j₁ ≠ 0 →
      ∃ i₂ j₂ : Fin n, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ EMat i₂ j₁ = 0 ∧ EMat i₁ j₂ = 0 ∧
        EMat i₂ j₂ = 0 := by
    intro i₁ j₁ _
    let C1 := (Finset.univ.filter fun i₂ : Fin n ↦ EMat i₂ j₁ = 0).erase i₁
    let R1 := (Finset.univ.filter fun j₂ : Fin n ↦ EMat i₁ j₂ = 0).erase j₁
    let S := C1 ×ˢ R1
    let Bad := S.filter fun p ↦ EMat p.1 p.2 ≠ 0
    have hBad_le : (Bad.card : ℝ) ≤ 15 * (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ _)))).trans hsparse
    have hC1_ge : (n : ℝ) / 4 - 1 ≤ (C1.card : ℝ) := by
      have hp := Finset.pred_card_le_card_erase
        (s := Finset.univ.filter fun i₂ : Fin n ↦ EMat i₂ j₁ = 0) (a := i₁)
      have h1 : ((Finset.univ.filter fun i₂ : Fin n ↦ EMat i₂ j₁ = 0).card : ℝ) ≤
          (C1.card : ℝ) + 1 := by exact_mod_cast (by dsimp [C1]; omega)
      linarith [hcol0 j₁]
    have hR1_ge : (n : ℝ) / 4 - 1 ≤ (R1.card : ℝ) := by
      have hp := Finset.pred_card_le_card_erase
        (s := Finset.univ.filter fun j₂ : Fin n ↦ EMat i₁ j₂ = 0) (a := j₁)
      have h1 : ((Finset.univ.filter fun j₂ : Fin n ↦ EMat i₁ j₂ = 0).card : ℝ) ≤
          (R1.card : ℝ) + 1 := by exact_mod_cast (by dsimp [R1]; omega)
      linarith [hrow0 i₁]
    have hS_gt : (Bad.card : ℝ) < (S.card : ℝ) := by
      have hn_r : (25000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hC1_nn : (n : ℝ) / 5 ≤ (C1.card : ℝ) := by linarith
      have hR1_nn : (n : ℝ) / 5 ≤ (R1.card : ℝ) := by linarith
      have hS_eq : (S.card : ℝ) = (C1.card : ℝ) * (R1.card : ℝ) := by
        dsimp [S]; rw [Finset.card_product, Nat.cast_mul]
      have hprod : ((n : ℝ) / 5) ^ 2 ≤ (S.card : ℝ) := by
        rw [hS_eq]; nlinarith
      nlinarith
    have hS_ne : (S \ Bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : (S.card : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith
    obtain ⟨⟨i₂, j₂⟩, hp⟩ := hS_ne
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_filter] at hp
    obtain ⟨⟨hi2, hj2⟩, hnot⟩ := hp
    have hi2' := Finset.mem_erase.mp hi2
    have hj2' := Finset.mem_erase.mp hj2
    have hnz : EMat i₂ j₂ = 0 := by
      by_contra he
      exact hnot ⟨Finset.mem_product.mpr ⟨hi2, hj2⟩, he⟩
    exact ⟨i₂, j₂, hi2'.1.symm, hj2'.1.symm,
      (Finset.mem_filter.mp hi2'.2).2, (Finset.mem_filter.mp hj2'.2).2, hnz⟩
  have hpairwise : ∀ i₁ j₁ i₃ j₃ : Fin n, EMat i₁ j₁ ≠ 0 → EMat i₃ j₃ ≠ 0 →
      i₁ = i₃ ∨ j₁ = j₃ := by
    intro i₁ j₁ i₃ j₃ hp1 hp3
    by_contra hne
    push Not at hne
    obtain ⟨hi13, hj13⟩ := hne
    let C1 := ((Finset.univ.filter fun i₂ : Fin n ↦ EMat i₂ j₁ = 0).erase i₁).erase i₃
    let C3 := ((Finset.univ.filter fun i₄ : Fin n ↦ EMat i₄ j₃ = 0).erase i₁).erase i₃
    let R1 := ((Finset.univ.filter fun j₂ : Fin n ↦ EMat i₁ j₂ = 0).erase j₁).erase j₃
    let R3 := ((Finset.univ.filter fun j₄ : Fin n ↦ EMat i₃ j₄ = 0).erase j₁).erase j₃
    let S := C1 ×ˢ C3 ×ˢ R1 ×ˢ R3
    have hn_r : (25000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have herase2 : ∀ (A : Finset (Fin n)) (x y : Fin n),
        (n : ℝ) / 4 ≤ (A.card : ℝ) → (n : ℝ) / 5 ≤ (((A.erase x).erase y).card : ℝ) := by
      intro A x y hA
      have h1 : A.card ≤ ((A.erase x).erase y).card + 2 := by
        have ha1 := Finset.pred_card_le_card_erase (s := A) (a := x)
        have ha2 := Finset.pred_card_le_card_erase (s := A.erase x) (a := y)
        omega
      have h1R : (A.card : ℝ) ≤ (((A.erase x).erase y).card : ℝ) + 2 := by exact_mod_cast h1
      linarith
    have hC1 : (n : ℝ) / 5 ≤ (C1.card : ℝ) := herase2 _ _ _ (hcol0 j₁)
    have hC3 : (n : ℝ) / 5 ≤ (C3.card : ℝ) := herase2 _ _ _ (hcol0 j₃)
    have hR1 : (n : ℝ) / 5 ≤ (R1.card : ℝ) := herase2 _ _ _ (hrow0 i₁)
    have hR3 : (n : ℝ) / 5 ≤ (R3.card : ℝ) := herase2 _ _ _ (hrow0 i₃)
    let NZ := Finset.univ.filter fun p : Fin n × Fin n ↦ EMat p.1 p.2 ≠ 0
    let BadEq1 := S.filter fun q ↦ q.1 = q.2.1
    let BadEq2 := S.filter fun q ↦ q.2.2.1 = q.2.2.2
    let BadNZ1 := S.filter fun q ↦ EMat q.1 q.2.2.1 ≠ 0
    let BadNZ3 := S.filter fun q ↦ EMat q.2.1 q.2.2.2 ≠ 0
    let Bad := BadEq1 ∪ (BadEq2 ∪ (BadNZ1 ∪ BadNZ3))
    have hBad1 : (BadEq1.card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hinj : BadEq1.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
        refine Finset.card_le_card_of_injOn (fun q ↦ (q.1, q.2.2.1, q.2.2.2))
          (fun _ _ ↦ Finset.mem_univ _) fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
        have hq1e := (Finset.mem_filter.mp hq₁).2
        have hq2e := (Finset.mem_filter.mp hq₂).2
        have h1 : q₁.1 = q₂.1 := (Prod.ext_iff.mp heq).1
        have h2 : q₁.2.2.1 = q₂.2.2.1 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
        have h3 : q₁.2.2.2 = q₂.2.2.2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
        exact Prod.ext h1 (Prod.ext (hq1e.symm.trans (h1.trans hq2e)) (Prod.ext h2 h3))
      have hc : (Finset.univ : Finset (Fin n × Fin n × Fin n)).card = n ^ 3 := by
        simp; ring
      rw [hc] at hinj; exact_mod_cast hinj
    have hBad2 : (BadEq2.card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hinj : BadEq2.card ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := by
        refine Finset.card_le_card_of_injOn (fun q ↦ (q.1, q.2.1, q.2.2.1))
          (fun _ _ ↦ Finset.mem_univ _) fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
        have hq1e := (Finset.mem_filter.mp hq₁).2
        have hq2e := (Finset.mem_filter.mp hq₂).2
        have h1 : q₁.1 = q₂.1 := (Prod.ext_iff.mp heq).1
        have h2 : q₁.2.1 = q₂.2.1 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
        have h3 : q₁.2.2.1 = q₂.2.2.1 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (hq1e.symm.trans (h3.trans hq2e))))
      have hc : (Finset.univ : Finset (Fin n × Fin n × Fin n)).card = n ^ 3 := by
        simp; ring
      rw [hc] at hinj; exact_mod_cast hinj
    have hBadNZ1 : (BadNZ1.card : ℝ) ≤ 15 * (n : ℝ) ^ 3 := by
      have hinj : BadNZ1.card ≤ (NZ ×ˢ (Finset.univ : Finset (Fin n × Fin n))).card := by
        refine Finset.card_le_card_of_injOn (fun q ↦ ((q.1, q.2.2.1), (q.2.1, q.2.2.2)))
          (fun q hq ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _⟩)
          fun q₁ _ q₂ _ heq ↦ ?_
        have hA := (Prod.ext_iff.mp heq).1
        have hB := (Prod.ext_iff.mp heq).2
        exact Prod.ext (Prod.ext_iff.mp hA).1
          (Prod.ext (Prod.ext_iff.mp hB).1 (Prod.ext (Prod.ext_iff.mp hA).2 (Prod.ext_iff.mp hB).2))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hinj
      have hinjR : (BadNZ1.card : ℝ) ≤ (NZ.card : ℝ) * (n : ℝ) ^ 2 := by
        have : (BadNZ1.card : ℝ) ≤ ((NZ.card * (n * n) : ℕ) : ℝ) := Nat.cast_le.mpr hinj
        push_cast at this; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
      nlinarith [hsparse]
    have hBadNZ3 : (BadNZ3.card : ℝ) ≤ 15 * (n : ℝ) ^ 3 := by
      have hinj : BadNZ3.card ≤ (NZ ×ˢ (Finset.univ : Finset (Fin n × Fin n))).card := by
        refine Finset.card_le_card_of_injOn (fun q ↦ ((q.2.1, q.2.2.2), (q.1, q.2.2.1)))
          (fun q hq ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _⟩)
          fun q₁ _ q₂ _ heq ↦ ?_
        have hA := (Prod.ext_iff.mp heq).1
        have hB := (Prod.ext_iff.mp heq).2
        exact Prod.ext (Prod.ext_iff.mp hB).1
          (Prod.ext (Prod.ext_iff.mp hA).1 (Prod.ext (Prod.ext_iff.mp hB).2 (Prod.ext_iff.mp hA).2))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hinj
      have hinjR : (BadNZ3.card : ℝ) ≤ (NZ.card : ℝ) * (n : ℝ) ^ 2 := by
        have : (BadNZ3.card : ℝ) ≤ ((NZ.card * (n * n) : ℕ) : ℝ) := Nat.cast_le.mpr hinj
        push_cast at this; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
      nlinarith [hsparse]
    have hBad_le : (Bad.card : ℝ) ≤ 32 * (n : ℝ) ^ 3 := by
      have hnat : Bad.card ≤ BadEq1.card + BadEq2.card + BadNZ1.card + BadNZ3.card := by
        dsimp [Bad]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _) |>.trans_eq (by omega)
      have hR : (Bad.card : ℝ) ≤
          (BadEq1.card : ℝ) + (BadEq2.card : ℝ) + (BadNZ1.card : ℝ) + (BadNZ3.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hS_ge : ((n : ℝ) / 5) ^ 4 ≤ (S.card : ℝ) := by
      have hSe : (S.card : ℝ) =
          (C1.card : ℝ) * (C3.card : ℝ) * (R1.card : ℝ) * (R3.card : ℝ) := by
        dsimp [S]; simp only [Finset.card_product, Nat.cast_mul]; ring
      rw [hSe]
      have h0 : 0 ≤ (n : ℝ) / 5 := by linarith
      have h12 : ((n : ℝ) / 5) ^ 2 ≤ (C1.card : ℝ) * (C3.card : ℝ) := by nlinarith
      have h34 : ((n : ℝ) / 5) ^ 2 ≤ (R1.card : ℝ) * (R3.card : ℝ) := by nlinarith
      nlinarith
    have hpow4 : 32 * (n : ℝ) ^ 3 < ((n : ℝ) / 5) ^ 4 := by
      have hsub : ((n : ℝ) / 5) ^ 4 - 32 * (n : ℝ) ^ 3 =
          (n : ℝ) ^ 3 * ((n : ℝ) - 20000) / 625 := by ring
      have hnum : 0 < (n : ℝ) ^ 3 * ((n : ℝ) - 20000) := by
        have hpos3 : 0 < (n : ℝ) ^ 3 := by positivity
        have hdiff : 0 < (n : ℝ) - 20000 := by linarith
        exact mul_pos hpos3 hdiff
      linarith [div_pos hnum (by norm_num : (0 : ℝ) < 625)]
    have hS_ne : (S \ Bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : (S.card : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith
    obtain ⟨⟨i₂, i₄, j₂, j₄⟩, hq⟩ := hS_ne
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hq
    obtain ⟨⟨hi2, hi4, hj2, hj4⟩, hnot_bad⟩ := hq
    have hne_i24 : i₂ ≠ i₄ := fun e ↦ hnot_bad (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hi2, Finset.mem_product.mpr ⟨hi4, Finset.mem_product.mpr ⟨hj2, hj4⟩⟩⟩, e⟩))
    have hne_j24 : j₂ ≠ j₄ := fun e ↦ hnot_bad (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hi2, Finset.mem_product.mpr ⟨hi4, Finset.mem_product.mpr ⟨hj2, hj4⟩⟩⟩, e⟩)))
    have h22 : EMat i₂ j₂ = 0 := by
      by_contra h
      exact hnot_bad (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hi2, Finset.mem_product.mpr ⟨hi4, Finset.mem_product.mpr ⟨hj2, hj4⟩⟩⟩, h⟩))))
    have h44 : EMat i₄ j₄ = 0 := by
      by_contra h
      exact hnot_bad (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hi2, Finset.mem_product.mpr ⟨hi4, Finset.mem_product.mpr ⟨hj2, hj4⟩⟩⟩, h⟩))))
    have hi2' := Finset.mem_erase.mp hi2
    have hi2'' := Finset.mem_erase.mp hi2'.2
    have hi4' := Finset.mem_erase.mp hi4
    have hi4'' := Finset.mem_erase.mp hi4'.2
    have hj2' := Finset.mem_erase.mp hj2
    have hj2'' := Finset.mem_erase.mp hj2'.2
    have hj4' := Finset.mem_erase.mp hj4
    have hj4'' := Finset.mem_erase.mp hj4'.2
    have h21 : EMat i₂ j₁ = 0 := (Finset.mem_filter.mp hi2''.2).2
    have h43 : EMat i₄ j₃ = 0 := (Finset.mem_filter.mp hi4''.2).2
    have h12 : EMat i₁ j₂ = 0 := (Finset.mem_filter.mp hj2''.2).2
    have h34 : EMat i₃ j₄ = 0 := (Finset.mem_filter.mp hj4''.2).2
    have hc := hcompat_zero i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ hi2''.1.symm hi13 hi4''.1.symm
      hi2'.1 hne_i24 hi4'.1.symm hj2''.1.symm hj13 hj4''.1.symm hj2'.1 hne_j24
      hj4'.1.symm
    have hr1 : rectInt i₁ i₂ j₁ j₂ = EMat i₁ j₁ := by
      dsimp [rectInt]; rw [h22, h12, h21]; ring
    have hr2 : rectInt i₃ i₄ j₃ j₄ = EMat i₃ j₃ := by
      dsimp [rectInt]; rw [h44, h34, h43]; ring
    rw [hr1, hr2] at hc
    exact hc.elim hp1 hp3
  rcases row_or_col_of_pairwise_mat (fun i j ↦ EMat i j ≠ 0) hpairwise with
    ⟨I, hI⟩ | ⟨J, hJ⟩
  · exact isPermDictator_roundZeroOne_of_row_zero hdist hε e eMat hrep hclose I
      fun i j hi ↦ not_not.mp (hI i j hi)
  · let f' : Equiv.Perm (Fin n) → ℝ := fun π ↦ f π.symm
    have hdist' : IsCloseToBooleanLinf ε f' :=
      isCloseToBooleanLinf_iff.mpr fun π ↦ isCloseToBooleanLinf_iff.mp hdist π.symm
    have hrep' : ∀ π : Equiv.Perm (Fin n),
        f' π = e + ∑ i : Fin n, ∑ j : Fin n, eMat j i * permCoord i j π := fun π ↦ by
      dsimp [f']; rw [hrep π.symm, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [permCoord_symm]
    have hclose' : ∀ i j : Fin n, |eMat j i - (roundInt (eMat j i) : ℝ)| ≤ 2 * ε :=
      fun i j ↦ hclose j i
    have hdic' := isPermDictator_roundZeroOne_of_row_zero hdist' hε e (fun i j ↦ eMat j i)
      hrep' hclose' J fun i j hi ↦ not_not.mp (hJ j i hi)
    have hfun : (fun π : Equiv.Perm (Fin n) ↦ roundZeroOne (f π)) =
        fun π ↦ roundZeroOne (f' π.symm) := funext fun π ↦ by simp [f']
    rw [hfun]
    exact hdic'.comp_symm

/-- **Theorem 1.4 (Filmus)**: there exists an absolute constant $\varepsilon_0 > 0$ such that
for all $n \ge 1$ and $\varepsilon \le \varepsilon_0$, if $f : \mathrm{Perm}(\mathrm{Fin}\,n)
\to \mathbb{R}$ is linear and satisfies $\mathrm{dist}(f(\pi), \{0, 1\}) \le \varepsilon$ for
all $\pi$, then $g(\pi) = \mathrm{round}(f(\pi), \{0, 1\})$ is a permutation dictator. -/
theorem thm_main_4 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanLinf ε f → ε ≤ ε₀ →
        IsPermDictator (fun π ↦ roundZeroOne (f π)) := by
  refine ⟨1 / (8 * 25000 + 2), by norm_num, fun n _ f ε hl hdist hε ↦ ?_⟩
  have hdist' : ∀ π : Equiv.Perm (Fin n), distZeroOne (f π) ≤ ε :=
    isCloseToBooleanLinf_iff.mp hdist
  rcases Nat.lt_or_ge n 25000 with hn_small | hn_large
  · have hε_lt : ε < 1 / 4 := hε.trans_lt (by norm_num)
    obtain ⟨d, dMat, hd_dist, _, hd_rep⟩ := lem_linf_sparse hl hdist hε_lt
    let DMat : Fin n → Fin n → ℤ := fun i j ↦ roundZeroOneNegOne (dMat i j)
    let D : ℤ := roundInt (d + ∑ i : Fin n, (dMat i i - (DMat i i : ℝ)))
    let h : Equiv.Perm (Fin n) → ℝ := fun π ↦
      (D : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (DMat i j : ℝ) * permCoord i j π
    have hD_err : ∀ i j : Fin n, |dMat i j - (DMat i j : ℝ)| ≤ 2 * ε := fun i j ↦
      (abs_sub_roundZeroOneNegOne (dMat i j)).trans_le (hd_dist i j)
    have h1_dist : distZeroOne (f 1) ≤ ε := hdist' 1
    have hf1_eq : f 1 = d + ∑ i : Fin n, dMat i i := by
      rw [hd_rep 1, linear_sum_permCoord_apply]; simp
    let m : ℤ := ∑ i : Fin n, DMat i i
    have hD_eq : D = roundInt (f 1 - (m : ℝ)) := by
      dsimp [D, m]; congr 1
      rw [hf1_eq, Finset.sum_sub_distrib, Int.cast_sum]; ring
    have hDZ : D + m = roundInt (f 1) := by
      rw [hD_eq, roundInt_sub_intCast, sub_add_cancel]
    have hf1_int : |f 1 - ((D + m : ℤ) : ℝ)| ≤ ε := by
      rw [hDZ]
      have hround := abs_sub_roundZeroOne (f 1)
      have hbool_int : roundZeroOne (f 1) = (roundInt (f 1) : ℝ) := by
        rcases roundZeroOne_mem (f 1) with hb | hb
        · have hf1_lt : |f 1 - (0 : ℤ)| < 1 / 2 := by
            have := (hround.trans_le h1_dist).trans_lt (by linarith : ε < 1 / 2)
            rw [hb, sub_zero] at this
            simpa using this
          rw [hb, eq_roundInt_of_abs_sub_lt_half hf1_lt, Int.cast_zero]
        · have hf1_lt : |f 1 - (1 : ℤ)| < 1 / 2 := by
            have := (hround.trans_le h1_dist).trans_lt (by linarith : ε < 1 / 2)
            rw [hb] at this
            simpa using this
          rw [hb, eq_roundInt_of_abs_sub_lt_half hf1_lt, Int.cast_one]
      rw [← hbool_int]
      exact hround.trans_le h1_dist
    have hd_bound : |d - (D : ℝ)| ≤ (2 * (n : ℝ) + 1) * ε := by
      have hdiag : |∑ i : Fin n, (dMat i i - (DMat i i : ℝ))| ≤ 2 * (n : ℝ) * ε := by
        calc |∑ i : Fin n, (dMat i i - (DMat i i : ℝ))|
            ≤ ∑ i : Fin n, |dMat i i - (DMat i i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, 2 * ε := Finset.sum_le_sum fun i _ ↦ hD_err i i
          _ = 2 * (n : ℝ) * ε := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have heq : d - (D : ℝ) = (f 1 - ((D + m : ℤ) : ℝ)) -
          ∑ i : Fin n, (dMat i i - (DMat i i : ℝ)) := by
        have hsub : (∑ i : Fin n, (dMat i i - (DMat i i : ℝ))) =
            (∑ i : Fin n, dMat i i) - ∑ i : Fin n, (DMat i i : ℝ) :=
          Finset.sum_sub_distrib _ _
        rw [hf1_eq, Int.cast_add, hsub]; dsimp [m]; rw [Int.cast_sum]; ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith)
    have hfh : ∀ π : Equiv.Perm (Fin n), |f π - h π| ≤ (4 * (n : ℝ) + 1) * ε := fun π ↦ by
      rw [hd_rep π, linear_sum_permCoord_apply]
      dsimp [h]
      rw [linear_sum_permCoord_apply]
      have heq : (d + ∑ i : Fin n, dMat i (π i)) -
          ((D : ℝ) + ∑ i : Fin n, (DMat i (π i) : ℝ)) =
          (d - (D : ℝ)) + ∑ i : Fin n, (dMat i (π i) - (DMat i (π i) : ℝ)) := by
        have hsub : (∑ i : Fin n, (dMat i (π i) - (DMat i (π i) : ℝ))) =
            (∑ i : Fin n, dMat i (π i)) - ∑ i : Fin n, (DMat i (π i) : ℝ) :=
          Finset.sum_sub_distrib _ _
        rw [hsub]; ring
      rw [heq]
      have hsum_err : |∑ i : Fin n, (dMat i (π i) - (DMat i (π i) : ℝ))| ≤ 2 * (n : ℝ) * ε := by
        calc |∑ i : Fin n, (dMat i (π i) - (DMat i (π i) : ℝ))|
            ≤ ∑ i : Fin n, |dMat i (π i) - (DMat i (π i) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, 2 * ε := Finset.sum_le_sum fun i _ ↦ hD_err i (π i)
          _ = 2 * (n : ℝ) * ε := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc |(d - (D : ℝ)) + ∑ i : Fin n, (dMat i (π i) - (DMat i (π i) : ℝ))|
          ≤ |d - (D : ℝ)| + |∑ i : Fin n, (dMat i (π i) - (DMat i (π i) : ℝ))| :=
            abs_add_le _ _
        _ ≤ (4 * (n : ℝ) + 1) * ε := by linarith
    have hnR : (n : ℝ) ≤ 24999 := by exact_mod_cast Nat.le_pred_of_lt hn_small
    have hε0 : 0 ≤ ε := hdist.nonneg
    have hfh_half : ∀ π : Equiv.Perm (Fin n), |f π - h π| < 1 / 2 := fun π ↦ by
      have hbound : (4 * (n : ℝ) + 1) * ε ≤ (4 * 24999 + 1) * (1 / (8 * 25000 + 2)) :=
        mul_le_mul (by linarith) hε hε0 (by norm_num)
      have hnum : ((4 : ℝ) * 24999 + 1) * (1 / (8 * 25000 + 2)) < 1 / 2 := by norm_num
      linarith [hfh π]
    have hbool_h : IsBooleanValued h := isBooleanValued_iff.mpr fun π ↦ by
      let z : ℤ := D + ∑ i : Fin n, DMat i (π i)
      have hhz : h π = (z : ℝ) := by
        dsimp [h, z]; rw [linear_sum_permCoord_apply]; push_cast; ring
      have hdist_h : distZeroOne (h π) < 1 / 2 := by
        have htri : distZeroOne (h π) ≤ distZeroOne (f π) + |h π - f π| :=
          distZeroOne_le_add_abs_sub (h π) (f π)
        rw [abs_sub_comm] at htri
        have h1 : (4 * (n : ℝ) + 2) * ε ≤ (4 * 24999 + 2) * (1 / (8 * 25000 + 2)) :=
          mul_le_mul (by linarith) hε hε0 (by norm_num)
        have hnum : ((4 : ℝ) * 24999 + 2) * (1 / (8 * 25000 + 2)) < 1 / 2 := by norm_num
        linarith [hdist' π, hfh π]
      rw [hhz, distZeroOne_def, min_lt_iff] at hdist_h
      rw [hhz]
      rcases hdist_h with h0 | h1
      · have : -1 < z ∧ z < 1 := by
          obtain ⟨ha, hb⟩ := abs_lt.mp h0
          exact ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z),
            by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
        exact Or.inl (by exact_mod_cast (by omega : z = 0))
      · have : 0 < z ∧ z < 2 := by
          obtain ⟨ha, hb⟩ := abs_lt.mp h1
          exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) < z),
            by exact_mod_cast (by linarith : (z : ℝ) < 2)⟩
        exact Or.inr (by exact_mod_cast (by omega : z = 1))
    have hlin_h : IsPermLinear h := by
      obtain ⟨c₀, hc₀⟩ := isPermLinear_iff.mp (isPermLinear_const (α := Fin n) (D : ℝ))
      refine isPermLinear_iff.mpr ⟨fun i j ↦ c₀ i j + (DMat i j : ℝ), fun π ↦ ?_⟩
      simp_rw [add_mul, Finset.sum_add_distrib, ← hc₀ π]
      rfl
    have hdic_h : IsPermDictator h := thm_efp hbool_h hlin_h
    have heq_round : (fun π ↦ roundZeroOne (f π)) = h := funext fun π ↦
      roundZeroOne_eq_of_mem_zero_one_of_abs_sub_lt_half
        (isBooleanValued_iff.mp hbool_h π) (hfh_half π)
    rwa [heq_round]
  · exact lem_linf_sum_of_cosets hn_large hl hdist (hε.trans_lt (by norm_num))

end LinfMain

end Papers.arxiv_2107_07833
