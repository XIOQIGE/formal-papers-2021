module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.BlowupCube

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Grid Averaging and Upper Bound for Approximate Cubes

This module formalizes the grid averaging lemma and the density-exponent upper-bound proposition
for $\varepsilon$-approximate cubes $C_\varepsilon(m, k)$ in Section 3.2 of Rödl and Sales, *A
blurred view of Van der Waerden type theorems* (`arXiv:2102.04651`, `arXiv:2102.04651v2`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».exists_translate_filter_inter_card_ge`,
  `Papers.«arxiv-2102.04651».exists_translate_inter_card_ge`: the grid averaging lemma producing
  an integer shift $u$ with large intersection on $[N]^m$.
* `Papers.«arxiv-2102.04651».hasApproxCube_of_rpow_lt_card_of_le`,
  `Papers.«arxiv-2102.04651».hasApproxCube_of_rpow_lt_card`: density threshold
  $|S| > N^{m - c_2 / \log(1/\varepsilon)}$ forcing a $C_\varepsilon(m, k)$ inside $S \subseteq
  [N]^m$ for $m \ge 1$, $k \ge 3$, $0 < \varepsilon \le 1/2$, and $N \ge k$ (and hence $N \ge N_0$).
* `Papers.«arxiv-2102.04651».not_finalProp_smallN_erratum`,
  `Papers.«arxiv-2102.04651».not_finalProp_largeEps_erratum`: counterexamples when omitting the
  lower threshold $N \ge k$ (under $0 < \varepsilon < 1/125$ at $\varepsilon = 1/200, m = 1,
  k = 3, N = 2$) or an upper bound on $\varepsilon$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 3.2:
* Lemma 3.6:
  `Papers.«arxiv-2102.04651».exists_translate_inter_card_ge`,
  `Papers.«arxiv-2102.04651».exists_translate_filter_inter_card_ge`.
* Lines 869–875 (final unlabelled proposition):
  `Papers.«arxiv-2102.04651».hasApproxCube_of_rpow_lt_card_of_le`,
  `Papers.«arxiv-2102.04651».hasApproxCube_of_rpow_lt_card`,
  `Papers.«arxiv-2102.04651».not_finalProp_smallN_erratum`,
  `Papers.«arxiv-2102.04651».not_finalProp_largeEps_erratum`.

## Formalization notes

Statement discrepancies in Section 3.2 of `FuzzyAP_k.tex` (`arXiv:2102.04651v2`) formalized with
concrete counterexamples and repaired hypotheses:
1. The final proposition (lines 869–875) states $|S| > N^{m - c_2 (\log(1/\varepsilon))^{-1}}$
   without requiring $m \ge 1$, $k \ge 3$, a lower threshold $N \ge N_0$, or an upper bound such
   as $\varepsilon \le 1/2$:
   * Without $N \ge N_0$, witnessed under the section's standing assumption
     $0 < \varepsilon < 1/125$ at $\varepsilon = 1/200, m = 1, k = 3, N = 2$ for every $c_2 > 0$
     (`Papers.«arxiv-2102.04651».not_finalProp_smallN_erratum`).
   * Without an upper bound on $\varepsilon$, witnessed for $\varepsilon$ near $1$ across all
     $N \ge 2$ (`Papers.«arxiv-2102.04651».not_finalProp_largeEps_erratum`).
-/

public section

namespace Papers.arxiv_2102_04651

section Average

private lemma exists_translate_zero_N {m : ℕ} {A X : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m 0) {α : ℝ} (hα : 0 < α)
    (hX_card : α * ((0 : ℕ) : ℝ) ^ m ≤ (X.card : ℝ)) :
    let A' : Finset (Fin m → ℕ) :=
      (A.filter fun y ↦ ∀ j : Fin m, 0 ≤ (y j : ℤ) + (0 : Fin m → ℤ) j).image
        fun y j ↦ Int.toNat ((y j : ℤ) + (0 : Fin m → ℤ) j)
    (α / (2 : ℝ) ^ m) * (A.card : ℝ) ≤ ((X ∩ A').card : ℝ) ∧
      (α / (2 : ℝ) ^ m) * (A'.card : ℝ) ≤ ((X ∩ A').card : ℝ) := by
  intro A'
  have hA'_eq : A' = A := by
    ext z
    simp only [A', Finset.mem_image, Finset.mem_filter, Pi.zero_apply, add_zero,
      Nat.cast_nonneg, implies_true, and_true, Int.toNat_natCast]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
  rw [hA'_eq]
  suffices h : (α / (2 : ℝ) ^ m) * (A.card : ℝ) ≤ ((X ∩ A).card : ℝ) from ⟨h, h⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h_sub_sing : ∀ S : Finset (Fin 0 → ℕ), S ⊆ {fun _ : Fin 0 ↦ 0} := fun S s _ ↦
      Finset.mem_singleton.mpr (funext fun j ↦ Fin.elim0 j)
    rcases Finset.subset_singleton_iff.mp (h_sub_sing A) with hAe | hAs
    · simp [hAe]
    · have hX_ne : X.Nonempty := by
        by_contra hXe
        rw [Finset.not_nonempty_iff_eq_empty.mp hXe, Finset.card_empty] at hX_card
        simp only [pow_zero, mul_one, Nat.cast_zero] at hX_card
        linarith
      have hXs : X = {fun _ : Fin 0 ↦ 0} :=
        (Finset.subset_singleton_iff.mp (h_sub_sing X)).resolve_left
          (Finset.nonempty_iff_ne_empty.mp hX_ne)
      rw [hAs, hXs, Finset.inter_self, Finset.card_singleton]
      simp only [pow_zero, div_one, Nat.cast_one, mul_one]
      rw [hXs, Finset.card_singleton] at hX_card
      simp only [pow_zero, mul_one, Nat.cast_one] at hX_card
      exact hX_card
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hAe : A = ∅ := by rwa [boxFinset_zero_right hm1, Finset.subset_empty] at hA
    simp [hAe]

private lemma sum_inter_translate_card {m N : ℕ} {A X : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hX : X ⊆ boxFinset m N) :
    let translate (u : Fin m → ℤ) : Finset (Fin m → ℕ) :=
      (A.filter fun y ↦ ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j).image
        fun y j ↦ Int.toNat ((y j : ℤ) + u j)
    let U : Finset (Fin m → ℤ) :=
      Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ) + 1) (N : ℤ)
    ∑ u ∈ U, (X ∩ translate u).card = X.card * A.card := by
  intro translate U
  have h_mem_trans : ∀ u : Fin m → ℤ, ∀ x ∈ X,
      x ∈ translate u ↔ ∃ y ∈ A, u = fun j ↦ (x j : ℤ) - (y j : ℤ) := by
    intro u x _
    simp only [translate, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hyA, hynn⟩, hyx⟩
      refine ⟨y, hyA, funext fun j ↦ ?_⟩
      have hj := congrFun hyx j
      have h1 := hynn j
      omega
    · rintro ⟨y, hyA, rfl⟩
      refine ⟨y, ⟨hyA, fun j ↦ ?_⟩, funext fun j ↦ ?_⟩ <;> dsimp only <;> omega
  have h_in_U : ∀ x ∈ X, ∀ y ∈ A, (fun j ↦ (x j : ℤ) - (y j : ℤ)) ∈ U := by
    intro x hx y hy
    rw [Fintype.mem_piFinset]
    intro j
    have hx_bd := (mem_boxFinset.mp (hX hx)) j
    have hy_bd := (mem_boxFinset.mp (hA hy)) j
    rw [Finset.mem_Icc]
    omega
  have h1 : ∀ u ∈ U, (X ∩ translate u).card = ∑ x ∈ X, if x ∈ translate u then 1 else 0 := by
    intro u _
    have h_eq : X ∩ translate u = X.filter (· ∈ translate u) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
    rw [h_eq, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ x ∈ X, (∑ u ∈ U, if x ∈ translate u then 1 else 0) = A.card := by
    intro x hx
    have hfilt : U.filter (fun u ↦ x ∈ translate u) =
        A.image (fun y j ↦ (x j : ℤ) - (y j : ℤ)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, h_mem_trans u x hx]
      constructor
      · rintro ⟨_, y, hyA, rfl⟩; exact ⟨y, hyA, rfl⟩
      · rintro ⟨y, hyA, rfl⟩; exact ⟨h_in_U x hx y hyA, y, hyA, rfl⟩
    have hinj_y : Set.InjOn (fun (y : Fin m → ℕ) (j : Fin m) ↦ (x j : ℤ) - (y j : ℤ)) A := by
      intro y₁ _ y₂ _ heq
      ext j
      have := congrFun heq j
      dsimp only at this
      omega
    rw [← Finset.card_filter, hfilt, Finset.card_image_of_injOn hinj_y]
  calc
    ∑ x ∈ X, ∑ u ∈ U, (if x ∈ translate u then 1 else 0)
      = ∑ _x ∈ X, A.card := Finset.sum_congr rfl h2
    _ = X.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Grid averaging lemma (explicit filter-image form): for `A, X ⊆ [N]^m` with `α N^m ≤ |X|`,
there exists an integer shift `u : Fin m → ℤ` whose nonnegative translate
`A' = {y + u | y ∈ A, 0 ≤ y + u}` satisfies `A'.card ≤ A.card`, `(α / 2^m) |A| ≤ |X ∩ A'|`,
`(α / 2^m) |A'| ≤ |X ∩ A'|`, and admits a pullback `Y ⊆ A` mapping onto `X ∩ A'`. -/
theorem exists_translate_filter_inter_card_ge {m N : ℕ} {A X : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hX : X ⊆ boxFinset m N) {α : ℝ}
    (hX_card : α * (N : ℝ) ^ m ≤ (X.card : ℝ)) :
    ∃ u : Fin m → ℤ,
      let A' : Finset (Fin m → ℕ) :=
        (A.filter fun y ↦ ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j).image
          fun y j ↦ Int.toNat ((y j : ℤ) + u j)
      A'.card ≤ A.card ∧
        (∃ Y ⊆ A,
          Y.image (fun y j ↦ Int.toNat ((y j : ℤ) + u j)) = X ∩ A' ∧
          (∀ y ∈ Y, ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j) ∧
          Y.card = (X ∩ A').card) ∧
        (α / (2 : ℝ) ^ m) * (A.card : ℝ) ≤ ((X ∩ A').card : ℝ) ∧
        (α / (2 : ℝ) ^ m) * (A'.card : ℝ) ≤ ((X ∩ A').card : ℝ) := by
  classical
  let translate (u : Fin m → ℤ) : Finset (Fin m → ℕ) :=
    (A.filter fun y ↦ ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j).image
      fun y j ↦ Int.toNat ((y j : ℤ) + u j)
  have h_sub_card : ∀ u : Fin m → ℤ, (translate u).card ≤ A.card := fun u ↦
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have h_pullback : ∀ u : Fin m → ℤ,
      ∃ Y ⊆ A,
        Y.image (fun y j ↦ Int.toNat ((y j : ℤ) + u j)) = X ∩ translate u ∧
        (∀ y ∈ Y, ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j) ∧
        Y.card = (X ∩ translate u).card := by
    intro u
    let Y : Finset (Fin m → ℕ) :=
      (A.filter fun y ↦ ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j).filter
        fun y ↦ (fun j ↦ Int.toNat ((y j : ℤ) + u j)) ∈ X
    have him : (Y.image fun y j ↦ Int.toNat ((y j : ℤ) + u j)) = X ∩ translate u := by
      ext z
      simp only [Y, translate, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨y, ⟨⟨hyA, hynn⟩, hyX⟩, rfl⟩
        exact ⟨hyX, y, ⟨hyA, hynn⟩, rfl⟩
      · rintro ⟨hzX, y, ⟨hyA, hynn⟩, rfl⟩
        exact ⟨y, ⟨⟨hyA, hynn⟩, hzX⟩, rfl⟩
    have hinj_on :
        Set.InjOn (fun (y : Fin m → ℕ) (j : Fin m) ↦ Int.toNat ((y j : ℤ) + u j)) Y := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).2
      ext j
      have hj := congrFun heq j; dsimp only at hj
      have h1j := h1 j; have h2j := h2 j; omega
    refine ⟨Y, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), him,
      fun y hy j ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 j, ?_⟩
    rw [← him, Finset.card_image_of_injOn hinj_on]
  by_cases hα : α ≤ 0
  · have hnonpos : ∀ S : Finset (Fin m → ℕ),
        (α / (2 : ℝ) ^ m) * (S.card : ℝ) ≤ ((X ∩ translate 0).card : ℝ) := fun S ↦
      le_trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hα (by positivity))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact ⟨0, h_sub_card 0, h_pullback 0, hnonpos A, hnonpos (translate 0)⟩
  push Not at hα
  by_cases hN0 : N = 0
  · subst hN0
    have h0 := exists_translate_zero_N hA hα hX_card
    exact ⟨0, h_sub_card 0, h_pullback 0, h0.1, h0.2⟩
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let U : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ) + 1) (N : ℤ)
  have hU_card : U.card = (2 * N) ^ m := by
    have hIcc : (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)).card = 2 * N := by rw [Int.card_Icc]; omega
    simp [U, Fintype.card_piFinset, hIcc]
  have hU_ne : U.Nonempty := by rw [← Finset.card_pos, hU_card]; positivity
  have hsum : ∑ u ∈ U, (X ∩ translate u).card = X.card * A.card :=
    sum_inter_translate_card hA hX
  have hexists : ∃ u ∈ U, X.card * A.card ≤ (2 * N) ^ m * (X ∩ translate u).card := by
    by_contra hlt_all
    push Not at hlt_all
    have hlt_sum :
        ∑ u ∈ U, (2 * N) ^ m * (X ∩ translate u).card < ∑ _u ∈ U, X.card * A.card :=
      Finset.sum_lt_sum_of_nonempty hU_ne fun u hu ↦ hlt_all u hu
    rw [← Finset.mul_sum, hsum, Finset.sum_const, hU_card, smul_eq_mul] at hlt_sum
    exact lt_irrefl _ hlt_sum
  obtain ⟨u, _, hu⟩ := hexists
  have h_real : (X.card : ℝ) * (A.card : ℝ) ≤
      (2 : ℝ) ^ m * (N : ℝ) ^ m * ((X ∩ translate u).card : ℝ) := by
    have hnat : ((X.card * A.card : ℕ) : ℝ) ≤
        (((2 * N) ^ m * (X ∩ translate u).card : ℕ) : ℝ) := by exact_mod_cast hu
    push_cast at hnat
    rwa [mul_pow] at hnat
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ m := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hineqA : (α / (2 : ℝ) ^ m) * (A.card : ℝ) ≤ ((X ∩ translate u).card : ℝ) := by
    have h1 : α * (N : ℝ) ^ m * (A.card : ℝ) ≤ (X.card : ℝ) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right hX_card (Nat.cast_nonneg _)
    have h2 : α * (N : ℝ) ^ m * (A.card : ℝ) ≤
        (2 : ℝ) ^ m * (N : ℝ) ^ m * ((X ∩ translate u).card : ℝ) := le_trans h1 h_real
    have h3 : (N : ℝ) ^ m * (α * (A.card : ℝ)) ≤
        (N : ℝ) ^ m * ((2 : ℝ) ^ m * ((X ∩ translate u).card : ℝ)) := by linarith
    have h4 := le_of_mul_le_mul_left h3 hN_pow_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ h2m_pos]
    linarith
  have hineqA' : (α / (2 : ℝ) ^ m) * ((translate u).card : ℝ) ≤ ((X ∩ translate u).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h_sub_card u)
      (div_nonneg hα.le h2m_pos.le)) hineqA
  exact ⟨u, h_sub_card u, h_pullback u, hineqA, hineqA'⟩

/-- Grid averaging lemma: for `A, X ⊆ [N]^m` with `α N^m ≤ |X|`, there exists an integer shift
`u : Fin m → ℤ` such that the genuine `ℤ^m`-translation `A' = A + u` (`|A'| = |A|`) satisfies
`|(X ∩ A')| ≥ (α / 2^m) |A'|` inside `ℤ^m`. -/
theorem exists_translate_inter_card_ge {m N : ℕ} {A X : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hX : X ⊆ boxFinset m N) {α : ℝ}
    (hX_card : α * (N : ℝ) ^ m ≤ (X.card : ℝ)) :
    ∃ u : Fin m → ℤ,
      let A' : Finset (Fin m → ℤ) := A.image fun y j ↦ (y j : ℤ) + u j
      let Xℤ : Finset (Fin m → ℤ) := X.image fun x j ↦ (x j : ℤ)
      A'.card = A.card ∧
        (α / (2 : ℝ) ^ m) * (A'.card : ℝ) ≤ ((Xℤ ∩ A').card : ℝ) := by
  classical
  obtain ⟨u, _, _, hineqA, _⟩ := exists_translate_filter_inter_card_ge hA hX hX_card
  refine ⟨u, ?_, ?_⟩
  · refine Finset.card_image_of_injective A fun y₁ y₂ heq ↦ funext fun j ↦ ?_
    have hj := congrFun heq j
    omega
  · set A' : Finset (Fin m → ℤ) := A.image fun y j ↦ (y j : ℤ) + u j
    set Xℤ : Finset (Fin m → ℤ) := X.image fun x j ↦ (x j : ℤ)
    let A_pos : Finset (Fin m → ℕ) :=
      (A.filter fun y ↦ ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j).image
        fun y j ↦ Int.toNat ((y j : ℤ) + u j)
    have hcard_eq : A'.card = A.card :=
      Finset.card_image_of_injective A fun y₁ y₂ heq ↦ funext fun j ↦ by
        have hj := congrFun heq j; omega
    let castZ : (Fin m → ℕ) → (Fin m → ℤ) := fun z j ↦ (z j : ℤ)
    have hcast_inj : Function.Injective castZ := fun z₁ z₂ heq ↦
      funext fun j ↦ Int.ofNat.inj (congrFun heq j)
    have him_sub : (X ∩ A_pos).image castZ ⊆ Xℤ ∩ A' := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hzX, hzA⟩ := Finset.mem_inter.mp hz
      refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hzX, ?_⟩
      obtain ⟨y, hy_filt, rfl⟩ := Finset.mem_image.mp hzA
      obtain ⟨hyA, hynn⟩ := Finset.mem_filter.mp hy_filt
      refine Finset.mem_image.mpr ⟨y, hyA, funext fun j ↦ ?_⟩
      dsimp only [castZ]
      exact (Int.toNat_of_nonneg (hynn j)).symm
    have hle_inter : (X ∩ A_pos).card ≤ (Xℤ ∩ A').card := by
      rw [← Finset.card_image_of_injective (X ∩ A_pos) hcast_inj]
      exact Finset.card_le_card him_sub
    have hle_interR : ((X ∩ A_pos).card : ℝ) ≤ ((Xℤ ∩ A').card : ℝ) := by
      exact_mod_cast hle_inter
    rw [hcard_eq]
    exact le_trans hineqA hle_interR

end Average

section FinalProp

/-- Statement discrepancy: omitting a lower threshold `N ≥ N₀` falsifies the density-exponent
implication even when `0 < ε < 1 / 125` (at `m = 1, k = 3, ε = 1 / 200, N = 2`) for every
`c₂ > 0`. -/
theorem not_finalProp_smallN_erratum (c₂ : ℝ) (hc₂ : 0 < c₂) :
    (2 : ℝ) ^ ((1 : ℝ) - c₂ / Real.log (1 / (1 / 200))) < ((boxFinset 1 2).card : ℝ) ∧
      ¬ HasApproxCube (1 / 200) 1 3 (boxFinset 1 2) := by
  have hlog200 : 0 < Real.log (1 / (1 / 200 : ℝ)) := by
    rw [one_div_div]
    exact Real.log_pos (by norm_num)
  have hexp_lt : (1 : ℝ) - c₂ / Real.log (1 / (1 / 200)) < 1 := by
    have hpos : 0 < c₂ / Real.log (1 / (1 / 200)) := div_pos hc₂ hlog200
    linarith
  have hrpow : (2 : ℝ) ^ ((1 : ℝ) - c₂ / Real.log (1 / (1 / 200))) < 2 := by
    calc
      (2 : ℝ) ^ ((1 : ℝ) - c₂ / Real.log (1 / (1 / 200))) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      _ = 2 := Real.rpow_one 2
  refine ⟨?_, ?_⟩
  · rw [card_boxFinset, pow_one, Nat.cast_ofNat]
    exact hrpow
  · rw [hasApproxCube_iff]
    rintro ⟨C, hCbox, hC⟩
    have hC_card : C.card = 3 ^ 1 := hC.card_eq
    have hle : C.card ≤ (boxFinset 1 2).card := Finset.card_le_card hCbox
    rw [hC_card, card_boxFinset] at hle
    omega

/-- Statement discrepancy: omitting an upper bound on `ε` (such as `ε ≤ 1 / 2`) falsifies the
density-exponent implication for every `c₂ > 0` across all `N ≥ 2`. -/
theorem not_finalProp_largeEps_erratum (c₂ : ℝ) (hc₂ : 0 < c₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N ≥ 2,
      ∃ S ⊆ boxFinset 1 N,
        (N : ℝ) ^ ((1 : ℝ) - c₂ / Real.log (1 / ε)) < (S.card : ℝ) ∧
          ¬ HasApproxCube ε 1 3 S := by
  let t : ℝ := min (c₂ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hc₂) (by norm_num)
  have ht_le : t ≤ c₂ / 2 := min_le_left _ _
  let ε : ℝ := Real.exp (-t)
  have hlog : Real.log (1 / ε) = t := by
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  have hexp_neg : (1 : ℝ) - c₂ / Real.log (1 / ε) < 0 := by
    rw [hlog]
    have hge : 2 ≤ c₂ / t := (le_div_iff₀ ht_pos).mpr (by linarith)
    linarith
  refine ⟨ε, Real.exp_pos (-t), fun N hN ↦ ?_⟩
  let S : Finset (Fin 1 → ℕ) := {fun _ ↦ 1}
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [mem_boxFinset]
    intro _
    exact ⟨le_rfl, by omega⟩
  · have hN1 : (1 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hrpow : (N : ℝ) ^ ((1 : ℝ) - c₂ / Real.log (1 / ε)) < 1 := by
      calc
        (N : ℝ) ^ ((1 : ℝ) - c₂ / Real.log (1 / ε)) < (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hN1 hexp_neg
        _ = 1 := Real.rpow_zero (N : ℝ)
    rw [Finset.card_singleton, Nat.cast_one]
    exact hrpow
  · rw [hasApproxCube_iff]
    rintro ⟨C, hCS, hC⟩
    have hC_card : C.card = 3 ^ 1 := hC.card_eq
    have hle : C.card ≤ S.card := Finset.card_le_card hCS
    rw [hC_card, Finset.card_singleton] at hle
    omega

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hlog : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h4
  have h4eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  linarith

private lemma container_threshold_le_of_rpow {m k N N_sz : ℕ} (hN1 : 1 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hlog_eps_gt_half : (1 / 2 : ℝ) < Real.log (1 / ε))
    (hM_ge3 : 3 ≤ (k : ℝ) * Real.sqrt m)
    (hN_sz_le :
      (N_sz : ℝ) ≤
        ((k : ℝ) * Real.sqrt m / ε) ^
          (2 * (k : ℝ) ^ m *
            Real.log (1 / (N : ℝ) ^
              (-((6 * (k : ℝ) ^ m * Real.log ((k : ℝ) * Real.sqrt m))⁻¹ /
                Real.log (1 / ε)))))) :
    N_sz ≤ N := by
  set K : ℝ := (k : ℝ) ^ m
  set M : ℝ := (k : ℝ) * Real.sqrt m
  set c' : ℝ := (6 * K * Real.log M)⁻¹
  have hlogM_gt1 : 1 < Real.log M :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le Real.exp_one_lt_three hM_ge3)
  have hlog_eps_pos : 0 < Real.log (1 / ε) := lt_trans (by norm_num) hlog_eps_gt_half
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hKpos : 0 < K := pow_pos (by nlinarith [Real.sqrt_nonneg m]) m
  have hlog_inv :
      Real.log (1 / (N : ℝ) ^ (-(c' / Real.log (1 / ε)))) =
        (c' / Real.log (1 / ε)) * Real.log N := by
    rw [one_div, Real.rpow_neg hN_pos.le, inv_inv, Real.log_rpow hN_pos]
  have hratio_le : Real.log (M / ε) / Real.log (1 / ε) ≤ 3 * Real.log M := by
    have hdiv1 : Real.log M / Real.log (1 / ε) ≤ 2 * Real.log M := by
      rw [div_le_iff₀ hlog_eps_pos]
      nlinarith [hlogM_gt1, hlog_eps_gt_half]
    have hdiv2 : Real.log (1 / ε) / Real.log (1 / ε) = 1 := div_self hlog_eps_pos.ne'
    have hlog_eq : Real.log (M / ε) = Real.log M + Real.log (1 / ε) := by
      rw [Real.log_div (by linarith) hε0.ne', one_div, Real.log_inv, sub_eq_add_neg]
    rw [hlog_eq, add_div, hdiv2]
    linarith
  have h_coeff : 2 * K * c' * (Real.log (M / ε) / Real.log (1 / ε)) ≤ 1 := by
    have h1 : 2 * K * c' * (Real.log (M / ε) / Real.log (1 / ε)) ≤
        2 * K * c' * (3 * Real.log M) :=
      mul_le_mul_of_nonneg_left hratio_le (by positivity)
    have h2 : 2 * K * c' * (3 * Real.log M) = 1 := by
      dsimp only [c']
      have hden : 6 * K * Real.log M ≠ 0 :=
        (mul_pos (mul_pos (by norm_num) hKpos) (by linarith)).ne'
      field_simp
      ring
    linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hexp_le :
      2 * K * (c' / Real.log (1 / ε) * Real.log N) * Real.log (M / ε) ≤ Real.log N := by
    calc
      2 * K * (c' / Real.log (1 / ε) * Real.log N) * Real.log (M / ε)
        = (2 * K * c' * (Real.log (M / ε) / Real.log (1 / ε))) * Real.log N := by ring
      _ ≤ 1 * Real.log N := mul_le_mul_of_nonneg_right h_coeff hlogN_nn
      _ = Real.log N := one_mul _
  have hrpow_N :
      (M / ε) ^ (2 * K * Real.log (1 / (N : ℝ) ^ (-(c' / Real.log (1 / ε))))) ≤ (N : ℝ) := by
    rw [Real.rpow_def_of_pos (div_pos (by linarith) hε0), hlog_inv, mul_comm (Real.log (M / ε))]
    calc
      Real.exp (2 * K * (c' / Real.log (1 / ε) * Real.log N) * Real.log (M / ε))
        ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hexp_le
      _ = (N : ℝ) := Real.exp_log hN_pos
  exact_mod_cast le_trans hN_sz_le hrpow_N

private lemma hasApproxCube_of_rpow_lt_card_largeN (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 3 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    let K : ℝ := (k : ℝ) ^ m
    let M : ℝ := (k : ℝ) * Real.sqrt m
    let c₂ : ℝ := (6 * K * Real.log M)⁻¹ / 2
    let N₁ : ℕ := max 1 (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c₂)))
    ∀ N : ℕ, N₁ ≤ N → ∀ S : Finset (Fin m → ℕ), S ⊆ boxFinset m N →
      (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) < (S.card : ℝ) →
      HasApproxCube ε m k S := by
  intro K M c₂ N₁ N hN S hS hScard
  have hM_ge3 : 3 ≤ M := by
    have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt this
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      (3 : ℝ) ≤ (k : ℝ) * 1 := by linarith
      _ ≤ (k : ℝ) * Real.sqrt m := mul_le_mul_of_nonneg_left hm1 (by positivity)
  have hlogM_gt1 : 1 < Real.log M :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le Real.exp_one_lt_three hM_ge3)
  let c' : ℝ := (6 * K * Real.log M)⁻¹
  have hc'_pos : 0 < c' := by
    have hKpos : 0 < K := by positivity
    exact inv_pos.mpr (mul_pos (mul_pos (by norm_num) hKpos) (by linarith))
  have hc₂_pos : 0 < c₂ := half_pos hc'_pos
  have hlog_eps_gt_half : (1 / 2 : ℝ) < Real.log (1 / ε) := by
    have h2le : 2 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    exact lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) h2le)
  have hlog_eps_pos : 0 < Real.log (1 / ε) := lt_trans (by norm_num) hlog_eps_gt_half
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge_pow : (2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c₂) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have h2m_le : (2 : ℝ) ^ m ≤ (N : ℝ) ^ (c₂ / Real.log (1 / ε)) := by
    have hpow_pos : 0 < c₂ / Real.log (1 / ε) := div_pos hc₂_pos hlog_eps_pos
    have h1 := Real.rpow_le_rpow (by positivity) hN_ge_pow hpow_pos.le
    have hlhs :
        ((2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c₂)) ^ (c₂ / Real.log (1 / ε)) =
          (2 : ℝ) ^ m := by
      rw [← Real.rpow_mul (by norm_num)]
      have hmul : (m : ℝ) * Real.log (1 / ε) / c₂ * (c₂ / Real.log (1 / ε)) = (m : ℝ) := by
        field_simp
      rw [hmul, Real.rpow_natCast]
    rwa [hlhs] at h1
  let α : ℝ := (N : ℝ) ^ (-(c' / Real.log (1 / ε)))
  let α₀ : ℝ := (2 : ℝ) ^ m * α
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hN_pos _
  have hα_le_half : α ≤ 1 / 2 := by
    have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hcp : c₂ / Real.log (1 / ε) ≤ c' / Real.log (1 / ε) :=
      div_le_div_of_nonneg_right (by dsimp only [c₂, c']; linarith) hlog_eps_pos.le
    have hpow_ge : (2 : ℝ) ^ m ≤ (N : ℝ) ^ (c' / Real.log (1 / ε)) :=
      le_trans h2m_le (Real.rpow_le_rpow_of_exponent_le hN1_real hcp)
    have h2_le_2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have : 2 ≤ 2 ^ m := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      exact_mod_cast this
    have hα_rw : α = ((N : ℝ) ^ (c' / Real.log (1 / ε)))⁻¹ := by
      dsimp only [α]
      exact Real.rpow_neg hN_pos.le (c' / Real.log (1 / ε))
    rw [hα_rw, one_div (2 : ℝ)]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (le_trans h2_le_2m hpow_ge)
  obtain ⟨N_sz, _, hN_sz_le, A, _, hA_sub, hA_prop⟩ :=
    exists_dense_approxCube_container hm hk hα_pos hα_le_half hε0 (le_trans hεhalf (by norm_num))
  have hN_sz_le_N : N_sz ≤ N :=
    container_threshold_le_of_rpow hN1 hε0 hlog_eps_gt_half hM_ge3 hN_sz_le
  have hA_boxN : A ⊆ boxFinset m N := by
    intro y hy
    rw [mem_boxFinset]
    intro j
    have hj := mem_boxFinset.mp (hA_sub hy) j
    exact ⟨hj.1, le_trans hj.2 hN_sz_le_N⟩
  have hS_dense : α₀ * (N : ℝ) ^ m ≤ (S.card : ℝ) := by
    have hmul_pow : (N : ℝ) ^ (-(c' / Real.log (1 / ε))) * (N : ℝ) ^ (m : ℝ) =
        (N : ℝ) ^ ((m : ℝ) - c' / Real.log (1 / ε)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hmul_c2 :
        (N : ℝ) ^ (c₂ / Real.log (1 / ε)) * (N : ℝ) ^ ((m : ℝ) - c' / Real.log (1 / ε)) =
          (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; dsimp only [c₂, c']; ring
    have hle : α₀ * (N : ℝ) ^ m ≤ (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
      calc
        α₀ * (N : ℝ) ^ m
          = (2 : ℝ) ^ m * (α * (N : ℝ) ^ (m : ℝ)) := by
            dsimp only [α₀]; rw [Real.rpow_natCast, mul_assoc]
        _ = (2 : ℝ) ^ m * (N : ℝ) ^ ((m : ℝ) - c' / Real.log (1 / ε)) := by
            dsimp only [α]; rw [hmul_pow]
        _ ≤ (N : ℝ) ^ (c₂ / Real.log (1 / ε)) *
              (N : ℝ) ^ ((m : ℝ) - c' / Real.log (1 / ε)) :=
            mul_le_mul_of_nonneg_right h2m_le (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := hmul_c2
    exact le_trans hle hScard.le
  obtain ⟨u, _, ⟨Y, hYA, hYim, hYnn, hYcard⟩, hdense, _⟩ :=
    exists_translate_filter_inter_card_ge hA_boxN hS hS_dense
  have hY_dense : α * (A.card : ℝ) ≤ (Y.card : ℝ) := by
    rw [hYcard]
    calc
      α * (A.card : ℝ) = (α₀ / (2 : ℝ) ^ m) * (A.card : ℝ) := by
        dsimp only [α₀]
        rw [mul_div_cancel_left₀ _ (by positivity)]
      _ ≤ _ := hdense
  obtain ⟨C, hCY, hC⟩ := hasApproxCube_iff.mp (hA_prop Y hYA hY_dense)
  have hCnn : ∀ y ∈ C, ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j := fun y hy j ↦ hYnn y (hCY hy) j
  rw [hasApproxCube_iff]
  refine ⟨C.image (fun y j ↦ Int.toNat ((y j : ℤ) + u j)), ?_, hC.image_translate_int u hCnn⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  have hz_im : (fun j ↦ Int.toNat ((y j : ℤ) + u j)) ∈
      Y.image (fun y j ↦ Int.toNat ((y j : ℤ) + u j)) :=
    Finset.mem_image.mpr ⟨y, hCY hy, rfl⟩
  rw [hYim] at hz_im
  exact (Finset.mem_inter.mp hz_im).1

private lemma card_le_of_not_hasApproxCube {m k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) {S : Finset (Fin m → ℕ)} (hS : S ⊆ boxFinset m N)
    (hfree : ¬ HasApproxCube ε m k S) :
    (S.card : ℝ) ≤ (N : ℝ) ^ m * (1 - 1 / (2 * (k : ℝ)) ^ m) := by
  let q : ℕ := N / k
  have hq1 : 1 ≤ q := Nat.div_pos hkN hk
  have hkq_le : k * q ≤ N := Nat.mul_div_le N k
  let subCube (a : Fin m → Fin q) : Finset (Fin m → ℕ) :=
    (boxFinset m k).image fun v j ↦ k * (a j).1 + v j
  have hsubCube_box : ∀ a : Fin m → Fin q, subCube a ⊆ boxFinset m N := by
    intro a z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_boxFinset] at hv ⊢
    intro j
    have hvj := hv j
    have ha_lt : (a j).1 + 1 ≤ q := (a j).2
    have hle_kq : k * (a j).1 + v j ≤ k * q := by
      calc
        k * (a j).1 + v j ≤ k * (a j).1 + k := Nat.add_le_add_left hvj.2 _
        _ = k * ((a j).1 + 1) := by ring
        _ ≤ k * q := Nat.mul_le_mul_left k ha_lt
    exact ⟨by omega, le_trans hle_kq hkq_le⟩
  have hsubCube_approx : ∀ a : Fin m → Fin q, IsApproxCube ε m k (subCube a) := by
    intro a
    let x : (Fin m → Fin k) ↪ (Fin m → ℕ) :=
      ⟨fun v j ↦ k * (a j).1 + 1 + (v j).1, fun v₁ v₂ hv ↦ by
        ext j
        have hj := congrFun hv j
        dsimp only at hj
        omega⟩
    have hx_apply : ∀ v j, x v j = k * (a j).1 + 1 + (v j).1 := fun _ _ ↦ rfl
    rw [isApproxCube_iff]
    refine ⟨x, ?_, WithLp.toLp 2 fun j ↦ ((k * (a j).1 + 1 : ℕ) : ℝ), 1, zero_lt_one, ?_⟩
    · ext z
      simp only [Finset.mem_map, Finset.mem_univ, true_and, subCube, Finset.mem_image,
        mem_boxFinset]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨fun j ↦ (v j).1 + 1, fun j ↦ ?_, ?_⟩
        · have hvj := (v j).2
          dsimp only
          omega
        · ext j; rw [hx_apply]; dsimp only; omega
      · rintro ⟨w, hw, rfl⟩
        refine ⟨fun j ↦ ⟨w j - 1, by have := (hw j).1; have := (hw j).2; omega⟩, ?_⟩
        ext j
        have hwj := (hw j).1
        rw [hx_apply]
        dsimp only
        omega
    · intro v
      have hzero :
          natVecToEuclidean (x v) -
            ((WithLp.toLp 2 fun j ↦ ((k * (a j).1 + 1 : ℕ) : ℝ)) +
              (1 : ℝ) • natVecToEuclidean fun j ↦ (v j).1) = 0 := by
        ext j
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          natVecToEuclidean_apply, PiLp.zero_apply, hx_apply]
        push_cast
        ring
      rw [hzero, norm_zero]
      positivity
  have hsubCube_disj : ∀ a₁ a₂ : Fin m → Fin q, a₁ ≠ a₂ →
      Disjoint (subCube a₁ \ S) (subCube a₂ \ S) := by
    intro a₁ a₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨v₁, hv₁, hv₁z⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz₁).1
    obtain ⟨v₂, hv₂, hv₂z⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz₂).1
    obtain ⟨j, hj⟩ : ∃ j : Fin m, a₁ j ≠ a₂ j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hz1j := congrFun hv₁z j
    have hz2j := congrFun hv₂z j
    have hv1j := mem_boxFinset.mp hv₁ j
    have hv2j := mem_boxFinset.mp hv₂ j
    have hneq_nat : (a₁ j).1 ≠ (a₂ j).1 := fun heq ↦ hj (Fin.ext heq)
    rcases lt_or_gt_of_ne hneq_nat with hlt | hlt
    · have hle : k * (a₁ j).1 + v₁ j ≤ k * (a₂ j).1 := by
        calc
          k * (a₁ j).1 + v₁ j ≤ k * (a₁ j).1 + k := Nat.add_le_add_left hv1j.2 _
          _ = k * ((a₁ j).1 + 1) := by ring
          _ ≤ k * (a₂ j).1 := Nat.mul_le_mul_left k hlt
      omega
    · have hle : k * (a₂ j).1 + v₂ j ≤ k * (a₁ j).1 := by
        calc
          k * (a₂ j).1 + v₂ j ≤ k * (a₂ j).1 + k := Nat.add_le_add_left hv2j.2 _
          _ = k * ((a₂ j).1 + 1) := by ring
          _ ≤ k * (a₁ j).1 := Nat.mul_le_mul_left k hlt
      omega
  let diff : Finset (Fin m → ℕ) :=
    (Finset.univ : Finset (Fin m → Fin q)).biUnion fun a ↦ subCube a \ S
  have hdiff_sub : diff ⊆ boxFinset m N \ S := by
    intro z hz
    obtain ⟨a, _, hza⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_sdiff.mpr ⟨hsubCube_box a (Finset.mem_sdiff.mp hza).1,
      (Finset.mem_sdiff.mp hza).2⟩
  have hqm_le_diff : q ^ m ≤ diff.card := by
    have hcard_bi : diff.card = ∑ a : Fin m → Fin q, (subCube a \ S).card :=
      Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ hsubCube_disj a₁ a₂ hne
    have h1_le : ∀ a : Fin m → Fin q, 1 ≤ (subCube a \ S).card := by
      intro a
      rw [Finset.one_le_card]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hfree (hasApproxCube_iff.mpr ⟨subCube a, hemp, hsubCube_approx a⟩)
    calc
      q ^ m = ∑ _a : Fin m → Fin q, 1 := by simp
      _ ≤ ∑ a : Fin m → Fin q, (subCube a \ S).card :=
          Finset.sum_le_sum fun a _ ↦ h1_le a
      _ = diff.card := hcard_bi.symm
  have hcard_sdiff : diff.card ≤ N ^ m - S.card := by
    calc
      diff.card ≤ (boxFinset m N \ S).card := Finset.card_le_card hdiff_sub
      _ = (boxFinset m N).card - S.card := Finset.card_sdiff_of_subset hS
      _ = N ^ m - S.card := by rw [card_boxFinset]
  have hnat_le : q ^ m + S.card ≤ N ^ m := by
    have h1 : q ^ m ≤ N ^ m - S.card := le_trans hqm_le_diff hcard_sdiff
    have hS_le : S.card ≤ N ^ m := by
      simpa [card_boxFinset] using Finset.card_le_card hS
    omega
  have hreal_le : (S.card : ℝ) ≤ (N : ℝ) ^ m - (q : ℝ) ^ m := by
    have hR : ((q ^ m + S.card : ℕ) : ℝ) ≤ ((N ^ m : ℕ) : ℝ) := by exact_mod_cast hnat_le
    push_cast at hR
    linarith
  have hN_lt_2kq : (N : ℝ) ≤ 2 * (k : ℝ) * (q : ℝ) := by
    have hdiv_mod : N < k * (q + 1) := by
      have h1 : k * q + N % k = N := Nat.div_add_mod N k
      have h2 : N % k < k := Nat.mod_lt N hk
      linarith
    have h2q : k * (q + 1) ≤ 2 * k * q := by
      calc
        k * (q + 1) ≤ k * (q + q) := Nat.mul_le_mul_left k (Nat.add_le_add_left hq1 q)
        _ = 2 * k * q := by ring
    exact_mod_cast (le_trans hdiv_mod.le h2q)
  have hdiv_le_q : (N : ℝ) / (2 * (k : ℝ)) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpow_le_q : (N : ℝ) ^ m / (2 * (k : ℝ)) ^ m ≤ (q : ℝ) ^ m := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hdiv_le_q m
  calc
    (S.card : ℝ) ≤ (N : ℝ) ^ m - (q : ℝ) ^ m := hreal_le
    _ ≤ (N : ℝ) ^ m - (N : ℝ) ^ m / (2 * (k : ℝ)) ^ m := by linarith
    _ = (N : ℝ) ^ m * (1 - 1 / (2 * (k : ℝ)) ^ m) := by ring

/-- Uniform-threshold density proposition (Proposition 3.7 for all `N ≥ k`): for `m ≥ 1` and
`k ≥ 3`, there exists `c₂ > 0` (depending only on `m` and `k`) such that for every
`0 < ε ≤ 1 / 2`, every `N ≥ k`, and every `S ⊆ [N]^m` with
`|S| > N^{m - c₂ / log (1 / ε)}`, `S` contains an `ε`-approximate cube `C_ε(m, k)`. -/
theorem hasApproxCube_of_rpow_lt_card_of_le :
    ∀ m ≥ 1, ∀ k ≥ 3, ∃ c₂ > 0,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ N : ℕ, k ≤ N →
          ∀ S : Finset (Fin m → ℕ), S ⊆ boxFinset m N →
            (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) < (S.card : ℝ) →
            HasApproxCube ε m k S := by
  intro m hm k hk
  let K : ℝ := (k : ℝ) ^ m
  let M : ℝ := (k : ℝ) * Real.sqrt m
  have hM_ge3 : 3 ≤ M := by
    have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt this
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      (3 : ℝ) ≤ (k : ℝ) * 1 := by linarith
      _ ≤ (k : ℝ) * Real.sqrt m := mul_le_mul_of_nonneg_left hm1 (by positivity)
  have hlogM_gt1 : 1 < Real.log M :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le Real.exp_one_lt_three hM_ge3)
  let c_upper : ℝ := (6 * K * Real.log M)⁻¹ / 2
  have hc_upper_pos : 0 < c_upper := by
    have hKpos : 0 < K := by positivity
    exact half_pos (inv_pos.mpr (mul_pos (mul_pos (by norm_num) hKpos) (by linarith)))
  let c₂ : ℝ := c_upper / ((m : ℝ) * (2 * (k : ℝ)) ^ m)
  have hden_ge1 : (1 : ℝ) ≤ (m : ℝ) * (2 * (k : ℝ)) ^ m := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hkR : (1 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hpow : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ m := one_le_pow₀ hkR
    nlinarith
  have hc₂_pos : 0 < c₂ := div_pos hc_upper_pos (by positivity)
  have hc₂_le : c₂ ≤ c_upper := div_le_self hc_upper_pos.le hden_ge1
  refine ⟨c₂, hc₂_pos, fun ε hε0 hεhalf N hkN S hS hScard ↦ ?_⟩
  have hlog_eps_gt_half : (1 / 2 : ℝ) < Real.log (1 / ε) := by
    have h2le : 2 ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    exact lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) h2le)
  have hlog_eps_pos : 0 < Real.log (1 / ε) := lt_trans (by norm_num) hlog_eps_gt_half
  let N₁ : ℕ := max 1 (Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c_upper)))
  by_cases hN_large : N₁ ≤ N
  · have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hexp_le : (m : ℝ) - c_upper / Real.log (1 / ε) ≤ (m : ℝ) - c₂ / Real.log (1 / ε) := by
      have := div_le_div_of_nonneg_right hc₂_le hlog_eps_pos.le
      linarith
    have hrpow_le : (N : ℝ) ^ ((m : ℝ) - c_upper / Real.log (1 / ε)) ≤
        (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real hexp_le
    exact hasApproxCube_of_rpow_lt_card_largeN m hm k hk hε0 hεhalf N hN_large S hS
      (lt_of_le_of_lt hrpow_le hScard)
  · push Not at hN_large
    have hN_gt1 : 1 < N := by omega
    have hN_lt_ceil : N < Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c_upper)) := by
      rcases lt_max_iff.mp hN_large with h | h
      · omega
      · exact h
    have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c_upper) := by
      by_contra hle
      push Not at hle
      have : Nat.ceil ((2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c_upper)) ≤ N := Nat.ceil_le.mpr hle
      omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlogN_lt : Real.log (N : ℝ) < (m : ℝ) * Real.log (1 / ε) / c_upper := by
      have h1 : Real.log (N : ℝ) <
          Real.log ((2 : ℝ) ^ ((m : ℝ) * Real.log (1 / ε) / c_upper)) :=
        Real.log_lt_log hN_pos hN_lt_pow
      rw [Real.log_rpow (by norm_num)] at h1
      have h2 : ((m : ℝ) * Real.log (1 / ε) / c_upper) * Real.log 2 ≤
          (m : ℝ) * Real.log (1 / ε) / c_upper :=
        mul_le_of_le_one_right (by positivity) hlog2_le_one
      linarith
    have hexp_bound :
        (c₂ / Real.log (1 / ε)) * Real.log (N : ℝ) ≤ 1 / (2 * (k : ℝ)) ^ m := by
      have h1 : (c₂ / Real.log (1 / ε)) * Real.log (N : ℝ) ≤
          (c₂ / Real.log (1 / ε)) * ((m : ℝ) * Real.log (1 / ε) / c_upper) :=
        mul_le_mul_of_nonneg_left hlogN_lt.le (by positivity)
      have h2 : (c₂ / Real.log (1 / ε)) * ((m : ℝ) * Real.log (1 / ε) / c_upper) =
          1 / (2 * (k : ℝ)) ^ m := by
        dsimp only [c₂]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hk0 : (2 * (k : ℝ)) ^ m ≠ 0 := by positivity
        field_simp [hlog_eps_pos.ne', hc_upper_pos.ne', hm0, hk0]
      linarith
    by_contra hfree
    have hcard_le := card_le_of_not_hasApproxCube (by omega) hkN hε0 hS hfree
    have h1sub : 1 - 1 / (2 * (k : ℝ)) ^ m ≤ Real.exp (-(1 / (2 * (k : ℝ)) ^ m)) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * (k : ℝ)) ^ m))]
    have hexp_mono :
        Real.exp (-(1 / (2 * (k : ℝ)) ^ m)) ≤
          Real.exp (-(c₂ / Real.log (1 / ε) * Real.log (N : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrpow_eq :
        (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) =
          (N : ℝ) ^ m * Real.exp (-(c₂ / Real.log (1 / ε) * Real.log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hN_pos]
      have harg : Real.log (N : ℝ) * ((m : ℝ) - c₂ / Real.log (1 / ε)) =
          (m : ℝ) * Real.log (N : ℝ) + -(c₂ / Real.log (1 / ε) * Real.log (N : ℝ)) := by ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hN_pos]
    have hfinal : (S.card : ℝ) ≤ (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := by
      calc
        (S.card : ℝ) ≤ (N : ℝ) ^ m * (1 - 1 / (2 * (k : ℝ)) ^ m) := hcard_le
        _ ≤ (N : ℝ) ^ m * Real.exp (-(1 / (2 * (k : ℝ)) ^ m)) :=
            mul_le_mul_of_nonneg_left h1sub (by positivity)
        _ ≤ (N : ℝ) ^ m * Real.exp (-(c₂ / Real.log (1 / ε) * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_mono (by positivity)
        _ = (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) := hrpow_eq.symm
    linarith

/-- For `m ≥ 1` and `k ≥ 3`, there exists `c₂ > 0` (depending only on `m` and `k`) such that for
every `0 < ε ≤ 1 / 2`, all sufficiently large `N` (in fact `N ≥ k`), and every `S ⊆ [N]^m` with
`|S| > N^{m - c₂ / log (1 / ε)}`, `S` contains an `ε`-approximate cube `C_ε(m, k)`. -/
theorem hasApproxCube_of_rpow_lt_card :
    ∀ m ≥ 1, ∀ k ≥ 3, ∃ c₂ > 0,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          ∀ S : Finset (Fin m → ℕ), S ⊆ boxFinset m N →
            (N : ℝ) ^ ((m : ℝ) - c₂ / Real.log (1 / ε)) < (S.card : ℝ) →
            HasApproxCube ε m k S := by
  intro m hm k hk
  obtain ⟨c₂, hc₂_pos, hbound⟩ := hasApproxCube_of_rpow_lt_card_of_le m hm k hk
  exact ⟨c₂, hc₂_pos, fun ε hε0 hεhalf ↦ ⟨k, by omega, hbound ε hε0 hεhalf⟩⟩

end FinalProp

end Papers.arxiv_2102_04651
