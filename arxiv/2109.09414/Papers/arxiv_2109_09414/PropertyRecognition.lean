module

/- Source paper attribution (adapted work):
   Adapted from: Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić,
   and Svetlana Zhilina, "What does Birkhoff-James orthogonality know about the norm?",
   arXiv:2109.09414 (2021-09-20), https://arxiv.org/abs/2109.09414.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2109_09414.DiOrthograph

import PaperLib.Analysis.NormedSpace.BirkhoffClique
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.TFAE

/-!
# Property Recognition via the Birkhoff–James Di-Orthograph

This module formalizes Section 2 of Arambašić–Guterman–Kuzma–Rajić–Zhilina (*"What does
Birkhoff-James orthogonality know about the norm?"*, `arXiv:2109.09414`), showing that the
directed Birkhoff–James orthogonality graph `Papers.arxiv_2109_09414.diOrthograph 𝕜 X` detects
infinite dimensionality, exact vector-space dimension, smoothness (in finite dimensions), and
strict convexity:

1. **Infinite dimensionality via infinite cliques**: `¬ FiniteDimensional 𝕜 X` holds if and only
   if `diOrthograph 𝕜 X` contains an infinite clique (equivalently, an infinite clique in
   `(diOrthograph 𝕜 X).toSimpleGraphStrict`).
2. **Dimension lower bounds and exact dimension**: for `2 ≤ n` and nontrivial `X`,
   `n ≤ Module.rank 𝕜 X` is equivalent both to extending every `(n - 1)`-tuple of lines by a
   common right-orthogonal line and to extending every directed chain of length `k ∈ [1, n - 1]`
   (and `dim_ge_tfae_vacuous_of_subsingleton` shows nontriviality is sharp); combining successive
   thresholds detects `Module.rank 𝕜 X = n` (`1 ≤ n`, without assuming nontriviality) and yields
   isomorphism invariance of `FiniteDimensional`, `n ≤ Module.rank`, and `Module.finrank`.
3. **Smoothness in finite dimensions**: when `2 ≤ Module.finrank 𝕜 X`, non-smoothness of `X` is
   characterized by the existence of a directed chain `x₀ → ⋯ → x_{n-2}` and two distinct
   lines `y ≠ y'` dominated by every `xᵢ`, yielding di-orthograph isomorphism invariance of
   `IsSmoothNorm`.
4. **Strict convexity**: for any normed space `X` over `𝕜 ∈ {ℝ, ℂ}`, `StrictConvexSpace ℝ X`
   holds if and only if the out-neighborhood map `(diOrthograph 𝕜 X).outNeighborSet` is
   injective.

## Main declarations

* `Papers.arxiv_2109_09414.not_finiteDimensional_iff_exists_infinite_clique_diOrthograph`,
  `Papers.arxiv_2109_09414.not_finiteDimensional_iff_exists_infinite_isClique_toSimpleGraphStrict`:
  infinite-clique characterizations of infinite dimensionality.
* `Papers.arxiv_2109_09414.dim_ge_tfae_diOrthograph`,
  `Papers.arxiv_2109_09414.dim_ge_tfae_vacuous_of_subsingleton`: three-way `List.TFAE`
  equivalence for `(n : Cardinal) ≤ Module.rank 𝕜 X` (`2 ≤ n`) under `[Nontrivial X]`, plus
  subsingleton vacuity confirming sharpness of `[Nontrivial X]`.
* `Papers.arxiv_2109_09414.rank_eq_nat_iff_diOrthograph`: exact dimension recognition (`1 ≤ n`).
* `Papers.arxiv_2109_09414.finiteDimensional_iff_of_diOrthograph_iso`,
  `Papers.arxiv_2109_09414.le_rank_iff_of_diOrthograph_iso`,
  `Papers.arxiv_2109_09414.finrank_eq_of_diOrthograph_iso`: invariance of finite dimensionality
  and dimension under di-orthograph isomorphisms.
* `Papers.arxiv_2109_09414.not_isSmoothNorm_iff_diOrthograph`,
  `Papers.arxiv_2109_09414.isSmoothNorm_iff_of_diOrthograph_iso`: finite-dimensional smoothness
  characterization and isomorphism invariance.
* `Papers.arxiv_2109_09414.strictConvexSpace_iff_injective_outNeighborSet_diOrthograph`:
  strict-convexity characterization via injectivity of `outNeighborSet`.

## Source correspondence (`BJDOG.tex`)

* `\label{prop:inft-dim}` (Proposition 2.2):
  `Papers.arxiv_2109_09414.not_finiteDimensional_iff_exists_infinite_clique_diOrthograph`,
  `Papers.arxiv_2109_09414.not_finiteDimensional_iff_exists_infinite_isClique_toSimpleGraphStrict`.
* `\label{lem:dim}` (Lemma 2.3): `Papers.arxiv_2109_09414.dim_ge_tfae_diOrthograph` (with
  `[Nontrivial X]`; sharpness shown by
  `Papers.arxiv_2109_09414.dim_ge_tfae_vacuous_of_subsingleton`).
* `\label{rem:dim}` (Remark 2.4): `Papers.arxiv_2109_09414.rank_eq_nat_iff_diOrthograph`,
  `Papers.arxiv_2109_09414.finiteDimensional_iff_of_diOrthograph_iso`,
  `Papers.arxiv_2109_09414.le_rank_iff_of_diOrthograph_iso`,
  `Papers.arxiv_2109_09414.finrank_eq_of_diOrthograph_iso`.
* `\label{lem:smooth-norm}` (Lemma 2.5):
  `Papers.arxiv_2109_09414.not_isSmoothNorm_iff_diOrthograph`,
  `Papers.arxiv_2109_09414.isSmoothNorm_iff_of_diOrthograph_iso`.
* `\label{lemma:not-strictly-convex}` (Lemma 2.6):
  `Papers.arxiv_2109_09414.strictConvexSpace_iff_injective_outNeighborSet_diOrthograph`
  (generalized to arbitrary dimension without assuming `2 ≤ Module.rank 𝕜 X`).

## Formalization notes

Lemma 2.3 (`dim_ge_tfae_diOrthograph`) adds `[Nontrivial X]` because `ℙ 𝕜 X` is empty when
`X = {0}` (`dim_ge_tfae_vacuous_of_subsingleton`).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09414

open NormedSpace

/-! ### Infinite Dimensionality via Infinite Cliques -/

section InfiniteCliques

/-- A normed space `X` over `𝕜 ∈ {ℝ, ℂ}` is infinite-dimensional if and only if its
Birkhoff–James di-orthograph `diOrthograph 𝕜 X` contains an infinite subset `S` whose distinct
vertices are pairwise adjacent in both directions. -/
theorem not_finiteDimensional_iff_exists_infinite_clique_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ¬ FiniteDimensional 𝕜 X ↔
      ∃ S : Set (ℙ 𝕜 X), S.Infinite ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (diOrthograph 𝕜 X).Adj u v := by
  simpa [diOrthograph_adj] using
    not_finiteDimensional_iff_exists_infinite_birkhoffClique (𝕜 := 𝕜) (E := X)

/-- A normed space `X` over `𝕜 ∈ {ℝ, ℂ}` is infinite-dimensional if and only if the strict
undirected graph `(diOrthograph 𝕜 X).toSimpleGraphStrict` contains an infinite clique. -/
theorem not_finiteDimensional_iff_exists_infinite_isClique_toSimpleGraphStrict
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ¬ FiniteDimensional 𝕜 X ↔
      ∃ S : Set (ℙ 𝕜 X), S.Infinite ∧ (diOrthograph 𝕜 X).toSimpleGraphStrict.IsClique S := by
  rw [not_finiteDimensional_iff_exists_infinite_clique_diOrthograph]
  refine ⟨fun ⟨S, hS_inf, hS_adj⟩ ↦ ⟨S, hS_inf, fun u hu v hv huv ↦ ?_⟩,
    fun ⟨S, hS_inf, hS_cliq⟩ ↦ ⟨S, hS_inf, fun u hu v hv huv ↦ (hS_cliq hu hv huv).2.1⟩⟩
  exact ⟨huv, hS_adj u hu v hv huv, hS_adj v hv u hu huv.symm⟩

end InfiniteCliques

/-! ### Dimension Recognition and Isomorphism Invariance -/

section DimensionRecognition

private lemma exists_birkhoff_exhaustive_chain {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E],
      Module.finrank 𝕜 E = k →
      ∃ x : Fin k → E,
        (∀ i, x i ≠ 0) ∧
        (∀ i j : Fin k, i < j → IsBirkhoffOrthogonal 𝕜 (x i) (x j)) ∧
        (∀ y : E, (∀ i, IsBirkhoffOrthogonal 𝕜 (x i) y) → y = 0) := by
  intro k
  induction k with
  | zero =>
    intro E _ _ _ hfin
    have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun y _ ↦ Subsingleton.elim y 0⟩
  | succ k ih =>
    intro E _ _ _ hfin
    have hpos : 0 < Module.finrank 𝕜 E := by omega
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨x₀, hx₀_norm, hx₀_sub⟩ :=
      exists_dualitySet_subsingleton_of_finiteDimensional (𝕜 := 𝕜) (E := E)
    have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; exact one_ne_zero)
    obtain ⟨f₀, hf₀⟩ := TauCeti.dualitySet_nonempty 𝕜 x₀
    have hf₀_eval : f₀ x₀ = 1 := by
      have h1 := (TauCeti.mem_dualitySet_iff.mp hf₀).1
      rw [hx₀_norm] at h1
      simpa using h1
    let E₁ : Submodule 𝕜 E := LinearMap.ker f₀.toLinearMap
    have hrange : LinearMap.range f₀.toLinearMap = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      exact ⟨c • x₀, by simp [hf₀_eval]⟩
    have hfin₁ : Module.finrank 𝕜 E₁ = k := by
      have hrk := LinearMap.finrank_range_add_finrank_ker f₀.toLinearMap
      rw [hrange, finrank_top, Module.finrank_self, hfin] at hrk
      change 1 + Module.finrank 𝕜 E₁ = k + 1 at hrk
      omega
    have horth_iff : ∀ v : E, IsBirkhoffOrthogonal 𝕜 x₀ v ↔ v ∈ E₁ := fun v ↦ by
      rw [isBirkhoffOrthogonal_iff_exists_dualitySet]
      refine ⟨fun ⟨g, hg, hgv⟩ ↦ ?_, fun hv ↦ ⟨f₀, hf₀, hv⟩⟩
      have hgf : g = f₀ := hx₀_sub hg hf₀
      change f₀ v = 0
      rwa [← hgf]
    obtain ⟨x', hx'_ne, hx'_orth, hx'_exh⟩ := ih (E := E₁) hfin₁
    let x : Fin (k + 1) → E := Fin.cons x₀ (fun i ↦ (x' i : E))
    refine ⟨x, fun i ↦ ?_, fun i j hij ↦ ?_, fun y hy ↦ ?_⟩
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact hx₀_ne
      · exact Subtype.coe_injective.ne (hx'_ne i')
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl 0)
        | succ j' => exact (horth_iff _).mpr (x' j').2
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' =>
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          rw [isBirkhoffOrthogonal_def]
          intro c
          exact isBirkhoffOrthogonal_def.mp (hx'_orth i' j' hij') c
    · have hy₀ : IsBirkhoffOrthogonal 𝕜 x₀ y := by simpa [x] using hy 0
      have hyE₁ : y ∈ E₁ := (horth_iff y).mp hy₀
      let y₁ : E₁ := ⟨y, hyE₁⟩
      have hy₁_orth : ∀ i : Fin k, IsBirkhoffOrthogonal 𝕜 (x' i) y₁ := fun i ↦ by
        rw [isBirkhoffOrthogonal_def]
        intro c
        exact isBirkhoffOrthogonal_def.mp (hy i.succ) c
      have hy₁0 : y₁ = 0 := hx'_exh y₁ hy₁_orth
      exact congrArg Subtype.val hy₁0

universe u v

private lemma exists_common_right_orthogonal_of_lt_rank {𝕜 : Type u} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {m : ℕ}
    (hm : (m : Cardinal) < Module.rank 𝕜 X) (x : Fin m → ℙ 𝕜 X) :
    ∃ y : ℙ 𝕜 X, ∀ i : Fin m, (diOrthograph 𝕜 X).Adj (x i) y := by
  choose f hf using fun i : Fin m ↦ TauCeti.dualitySet_nonempty 𝕜 (x i).rep
  let K : Submodule 𝕜 X := ⨅ i : Fin m, LinearMap.ker (f i).toLinearMap
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    let T : X →ₗ[𝕜] (Fin m → 𝕜) :=
      { toFun := fun v i ↦ f i v
        map_add' := fun u v ↦ funext fun i ↦ map_add (f i) u v
        map_smul' := fun c v ↦ funext fun i ↦ by simp }
    have hker : LinearMap.ker T = ⊥ := by
      rw [← hbot]
      ext v
      simp [T, K, funext_iff]
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hker
    have hle := T.lift_rank_le_of_injective hinj
    rw [rank_fun', Fintype.card_fin, Cardinal.lift_natCast] at hle
    have hlt : Cardinal.lift.{u} (m : Cardinal.{v}) < Cardinal.lift.{u} (Module.rank 𝕜 X) :=
      Cardinal.lift_lt.mpr hm
    rw [Cardinal.lift_natCast] at hlt
    exact (hlt.trans_le hle).false
  obtain ⟨v, hvK, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
  refine ⟨Projectivization.mk 𝕜 v hv_ne, fun i ↦ ?_⟩
  have hmk : Projectivization.mk 𝕜 (x i).rep (x i).rep_ne_zero = x i := (x i).mk_rep
  rw [← hmk, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet]
  exact ⟨f i, hf i, (Submodule.mem_iInf _).mp hvK i⟩

/-- For any normed space `X` over `𝕜 ∈ {ℝ, ℂ}` with `[Nontrivial X]` and any `n ≥ 2`, the
following three conditions are equivalent:
(i) every directed chain of length `k ∈ [1, n - 1]` in `diOrthograph 𝕜 X` extends to a vertex
dominated by all elements of the chain;
(ii) every `(n - 1)`-tuple of vertices in `diOrthograph 𝕜 X` is dominated by a common vertex;
(iii) `Module.rank 𝕜 X ≥ n`. -/
theorem dim_ge_tfae_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] {n : ℕ} (hn : 2 ≤ n) :
    List.TFAE
      [ ∀ k ∈ Set.Icc 1 (n - 1), ∀ x : Fin k → ℙ 𝕜 X,
          (∀ i j : Fin k, i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) →
            ∃ y : ℙ 𝕜 X, ∀ i : Fin k, (diOrthograph 𝕜 X).Adj (x i) y,
        ∀ x : Fin (n - 1) → ℙ 𝕜 X,
          ∃ y : ℙ 𝕜 X, ∀ i : Fin (n - 1), (diOrthograph 𝕜 X).Adj (x i) y,
        (n : Cardinal) ≤ Module.rank 𝕜 X ] := by
  tfae_have 3 → 2 := fun hrank x ↦ by
    have hlt : ((n - 1 : ℕ) : Cardinal) < Module.rank 𝕜 X := by
      have hcast : ((n - 1 : ℕ) : Cardinal) < (n : Cardinal) := by
        exact_mod_cast Nat.sub_lt (by omega) zero_lt_one
      exact hcast.trans_le hrank
    exact exists_common_right_orthogonal_of_lt_rank hlt x
  tfae_have 2 → 1 := fun h2 k hk x _ ↦ by
    have hk1 : 1 ≤ k := hk.1
    have hkn : k ≤ n - 1 := hk.2
    let x' : Fin (n - 1) → ℙ 𝕜 X := fun i ↦
      if hi : i.1 < k then x ⟨i.1, hi⟩ else x ⟨0, hk1⟩
    obtain ⟨y, hy⟩ := h2 x'
    refine ⟨y, fun i ↦ ?_⟩
    have hi_lt : i.1 < n - 1 := lt_of_lt_of_le i.isLt hkn
    have hxeq : x' ⟨i.1, hi_lt⟩ = x i := by
      simp [x', i.isLt]
    simpa [hxeq] using hy ⟨i.1, hi_lt⟩
  tfae_have 1 → 3 := fun h1 ↦ by
    by_contra! hlt
    have hfin_lt : Module.rank 𝕜 X < Cardinal.aleph0 :=
      hlt.trans (Cardinal.natCast_lt_aleph0)
    have : FiniteDimensional 𝕜 X := Module.rank_lt_aleph0_iff.mp hfin_lt
    let k : ℕ := Module.finrank 𝕜 X
    have hk_pos : 0 < k := Module.finrank_pos
    have hk_lt : k < n := by
      rw [← Nat.cast_lt (α := Cardinal), Module.finrank_eq_rank]
      exact hlt
    have hk_mem : k ∈ Set.Icc 1 (n - 1) := ⟨hk_pos, by omega⟩
    obtain ⟨u, hu_ne, hu_orth, hu_exh⟩ := exists_birkhoff_exhaustive_chain (𝕜 := 𝕜) k (E := X) rfl
    let x : Fin k → ℙ 𝕜 X := fun i ↦ Projectivization.mk 𝕜 (u i) (hu_ne i)
    have hx_chain : ∀ i j : Fin k, i < j → (diOrthograph 𝕜 X).Adj (x i) (x j) := fun i j hij ↦ by
      rw [diOrthograph_adj_mk]
      exact hu_orth i j hij
    obtain ⟨y, hy⟩ := h1 k hk_mem x hx_chain
    have hy_orth : ∀ i : Fin k, IsBirkhoffOrthogonal 𝕜 (u i) y.rep := fun i ↦ by
      have h := hy i
      rw [← y.mk_rep, diOrthograph_adj_mk] at h
      exact h
    exact y.rep_ne_zero (hu_exh y.rep hy_orth)
  tfae_finish

/-- For any subsingleton normed space `X` over `𝕜 ∈ {ℝ, ℂ}`, the projective space `ℙ 𝕜 X` is
empty, so both extension conditions at threshold `n = 2` (`n - 1 = 1`) hold vacuously while
`¬ ((2 : Cardinal) ≤ Module.rank 𝕜 X)`, confirming sharpness of `[Nontrivial X]` in
`dim_ge_tfae_diOrthograph`. -/
theorem dim_ge_tfae_vacuous_of_subsingleton {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Subsingleton X] :
    IsEmpty (ℙ 𝕜 X) ∧
      (∀ k ∈ Set.Icc 1 1, ∀ x : Fin k → ℙ 𝕜 X,
        (∀ i j : Fin k, i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) →
          ∃ y : ℙ 𝕜 X, ∀ i : Fin k, (diOrthograph 𝕜 X).Adj (x i) y) ∧
      (∀ x : Fin 1 → ℙ 𝕜 X,
        ∃ y : ℙ 𝕜 X, ∀ i : Fin 1, (diOrthograph 𝕜 X).Adj (x i) y) ∧
      ¬ ((2 : Cardinal) ≤ Module.rank 𝕜 X) := by
  have hEmpty : IsEmpty (ℙ 𝕜 X) := ⟨fun p ↦ p.rep_ne_zero (Subsingleton.elim p.rep 0)⟩
  refine ⟨hEmpty, fun k hk x _ ↦ ?_, fun x ↦ ?_, ?_⟩
  · exact (hEmpty.false (x ⟨0, hk.1⟩)).elim
  · exact (hEmpty.false (x 0)).elim
  · rw [rank_subsingleton' 𝕜 X]
    norm_num

/-- For any normed space `X` over `𝕜 ∈ {ℝ, ℂ}` and any `n ≥ 1`, `Module.rank 𝕜 X = n` holds if
and only if every directed chain of length `k ∈ [1, n - 1]` in `diOrthograph 𝕜 X` extends while
some directed chain of length `n` has no common out-neighbor. -/
theorem rank_eq_nat_iff_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ} (hn : 1 ≤ n) :
    Module.rank 𝕜 X = (n : Cardinal) ↔
      (∀ k ∈ Set.Icc 1 (n - 1), ∀ x : Fin k → ℙ 𝕜 X,
        (∀ i j : Fin k, i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) →
          ∃ y : ℙ 𝕜 X, ∀ i : Fin k, (diOrthograph 𝕜 X).Adj (x i) y) ∧
      ∃ x : Fin n → ℙ 𝕜 X,
        (∀ i j : Fin n, i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) ∧
          ¬ ∃ y : ℙ 𝕜 X, ∀ i : Fin n, (diOrthograph 𝕜 X).Adj (x i) y := by
  constructor
  · intro hrank
    have hpos : 0 < Module.rank 𝕜 X := by
      rw [hrank]
      exact_mod_cast (by omega : 0 < n)
    have : Nontrivial X := rank_pos_iff_nontrivial.mp hpos
    refine ⟨?_, ?_⟩
    · intro k hk x hx
      by_cases hn2 : 2 ≤ n
      · have h1 := ((dim_ge_tfae_diOrthograph (𝕜 := 𝕜) (X := X) hn2).out 3 1).mp hrank.symm.le
        exact h1 k hk x hx
      · have hk1 := hk.1
        have hk2 := hk.2
        omega
    · have hfin_lt : Module.rank 𝕜 X < Cardinal.aleph0 :=
        hrank ▸ Cardinal.natCast_lt_aleph0
      have : FiniteDimensional 𝕜 X := Module.rank_lt_aleph0_iff.mp hfin_lt
      have hfin : Module.finrank 𝕜 X = n := by
        rw [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank, hrank]
      obtain ⟨u, hu_ne, hu_orth, hu_exh⟩ :=
        exists_birkhoff_exhaustive_chain (𝕜 := 𝕜) n (E := X) hfin
      let x : Fin n → ℙ 𝕜 X := fun i ↦ Projectivization.mk 𝕜 (u i) (hu_ne i)
      refine ⟨x, fun i j hij ↦ by rw [diOrthograph_adj_mk]; exact hu_orth i j hij, ?_⟩
      rintro ⟨y, hy⟩
      have hy_orth : ∀ i : Fin n, IsBirkhoffOrthogonal 𝕜 (u i) y.rep := fun i ↦ by
        have h := hy i
        rw [← y.mk_rep, diOrthograph_adj_mk] at h
        exact h
      exact y.rep_ne_zero (hu_exh y.rep hy_orth)
  · rintro ⟨h_ext, x, hx_chain, hx_no⟩
    have : Nontrivial X := ⟨⟨(x ⟨0, hn⟩).rep, 0, (x ⟨0, hn⟩).rep_ne_zero⟩⟩
    have hge : (n : Cardinal) ≤ Module.rank 𝕜 X := by
      by_cases hn2 : 2 ≤ n
      · exact ((dim_ge_tfae_diOrthograph (𝕜 := 𝕜) (X := X) hn2).out 1 3).mp h_ext
      · have hn1 : n = 1 := by omega
        subst hn1
        simpa using Cardinal.one_le_iff_pos.mpr rank_pos
    have hn_succ : 2 ≤ n + 1 := by omega
    have hnot_ge : ¬ (((n + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 X) := by
      intro hsucc
      have h1 := ((dim_ge_tfae_diOrthograph (𝕜 := 𝕜) (X := X) hn_succ).out 3 1).mp hsucc
      have hmem : n ∈ Set.Icc 1 (n + 1 - 1) := ⟨hn, by omega⟩
      exact hx_no (h1 n hmem x hx_chain)
    have hlt : Module.rank 𝕜 X < ((n + 1 : ℕ) : Cardinal) := lt_of_not_ge hnot_ge
    have hfin_lt : Module.rank 𝕜 X < Cardinal.aleph0 :=
      hlt.trans Cardinal.natCast_lt_aleph0
    have : FiniteDimensional 𝕜 X := Module.rank_lt_aleph0_iff.mp hfin_lt
    rw [← Module.finrank_eq_rank 𝕜 X] at hge hlt ⊢
    norm_cast at hge hlt ⊢
    omega

/-- Di-orthograph isomorphisms preserve and reflect finite dimensionality. -/
theorem finiteDimensional_iff_of_diOrthograph_iso {𝕜₁ 𝕜₂ X Y : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    [NormedAddCommGroup X] [NormedSpace 𝕜₁ X] [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
    (T : (diOrthograph 𝕜₁ X).Iso (diOrthograph 𝕜₂ Y)) :
    FiniteDimensional 𝕜₁ X ↔ FiniteDimensional 𝕜₂ Y := by
  rw [← not_iff_not, not_finiteDimensional_iff_exists_infinite_clique_diOrthograph,
    not_finiteDimensional_iff_exists_infinite_clique_diOrthograph]
  constructor
  · rintro ⟨S, hS_inf, hS_adj⟩
    refine ⟨T '' S, hS_inf.image T.injective.injOn, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (congrArg T h)
    exact T.map_rel_iff.mpr (hS_adj u hu v hv huv')
  · rintro ⟨S, hS_inf, hS_adj⟩
    refine ⟨T.symm '' S, hS_inf.image T.symm.injective.injOn, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (congrArg T.symm h)
    exact T.symm.map_rel_iff.mpr (hS_adj u hu v hv huv')

/-- Di-orthograph isomorphisms preserve and reflect every natural-number lower bound
`(n : Cardinal) ≤ Module.rank`. -/
theorem le_rank_iff_of_diOrthograph_iso {𝕜₁ 𝕜₂ X Y : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    [NormedAddCommGroup X] [NormedSpace 𝕜₁ X] [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
    (T : (diOrthograph 𝕜₁ X).Iso (diOrthograph 𝕜₂ Y)) (n : ℕ) :
    (n : Cardinal) ≤ Module.rank 𝕜₁ X ↔ (n : Cardinal) ≤ Module.rank 𝕜₂ Y := by
  by_cases hX : Nontrivial X
  · obtain ⟨u, hu⟩ := exists_ne (0 : X)
    have : Nontrivial Y :=
      ⟨⟨(T (Projectivization.mk 𝕜₁ u hu)).rep, 0,
        (T (Projectivization.mk 𝕜₁ u hu)).rep_ne_zero⟩⟩
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hn : n = 0 := by omega
      subst hn
      simp
    · have hx1 : (1 : Cardinal) ≤ Module.rank 𝕜₁ X := Cardinal.one_le_iff_pos.mpr rank_pos
      have hy1 : (1 : Cardinal) ≤ Module.rank 𝕜₂ Y := Cardinal.one_le_iff_pos.mpr rank_pos
      simpa using iff_of_true hx1 hy1
    · have hn : 2 ≤ n := hn2
      have hX_tfae := (dim_ge_tfae_diOrthograph (𝕜 := 𝕜₁) (X := X) hn).out 3 2
      have hY_tfae := (dim_ge_tfae_diOrthograph (𝕜 := 𝕜₂) (X := Y) hn).out 3 2
      rw [hX_tfae, hY_tfae]
      constructor
      · intro hX_cond y
        obtain ⟨z, hz⟩ := hX_cond (fun i ↦ T.symm (y i))
        refine ⟨T z, fun i ↦ ?_⟩
        simpa using T.map_rel_iff.mpr (hz i)
      · intro hY_cond x
        obtain ⟨z, hz⟩ := hY_cond (fun i ↦ T (x i))
        refine ⟨T.symm z, fun i ↦ ?_⟩
        simpa using T.symm.map_rel_iff.mpr (hz i)
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    have : Subsingleton Y := (subsingleton_iff_forall_eq 0).mpr fun y ↦ by
      by_contra hy
      exact (T.symm (Projectivization.mk 𝕜₂ y hy)).rep_ne_zero (Subsingleton.elim _ 0)
    simp only [rank_subsingleton', nonpos_iff_eq_zero, Nat.cast_eq_zero]

/-- Di-orthograph isomorphisms preserve `Module.finrank` when the domain space is
finite-dimensional. -/
theorem finrank_eq_of_diOrthograph_iso {𝕜₁ 𝕜₂ X Y : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    [NormedAddCommGroup X] [NormedSpace 𝕜₁ X] [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
    [FiniteDimensional 𝕜₁ X]
    (T : (diOrthograph 𝕜₁ X).Iso (diOrthograph 𝕜₂ Y)) :
    Module.finrank 𝕜₁ X = Module.finrank 𝕜₂ Y := by
  have : FiniteDimensional 𝕜₂ Y := (finiteDimensional_iff_of_diOrthograph_iso T).mp ‹_›
  refine le_antisymm ?_ ?_
  · have hle : ((Module.finrank 𝕜₁ X : ℕ) : Cardinal) ≤ Module.rank 𝕜₂ Y :=
      (le_rank_iff_of_diOrthograph_iso T (Module.finrank 𝕜₁ X)).mp
        (by rw [Module.finrank_eq_rank])
    rw [← Module.finrank_eq_rank 𝕜₂ Y] at hle
    exact_mod_cast hle
  · have hle : ((Module.finrank 𝕜₂ Y : ℕ) : Cardinal) ≤ Module.rank 𝕜₁ X :=
      (le_rank_iff_of_diOrthograph_iso T (Module.finrank 𝕜₂ Y)).mpr
        (by rw [Module.finrank_eq_rank])
    rw [← Module.finrank_eq_rank 𝕜₁ X] at hle
    exact_mod_cast hle

end DimensionRecognition

/-! ### Smoothness Characterization in Finite Dimensions -/

section SmoothnessRecognition

private lemma exists_smooth_nonuniq_chain {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (u₀ w₁ w₂ : X) (hu₀ : u₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    (hw₂_span : w₂ ∈ Submodule.span 𝕜 ({u₀, w₁} : Set X))
    (horth₁ : IsBirkhoffOrthogonal 𝕜 u₀ w₁) (horth₂ : IsBirkhoffOrthogonal 𝕜 u₀ w₂) :
    ∀ r : ℕ, r + 2 ≤ Module.finrank 𝕜 X →
      ∃ u : Fin (r + 1) → X,
        u (Fin.last r) = u₀ ∧
        (∀ i, u i ≠ 0) ∧
        (∀ i j : Fin (r + 1), i < j → IsBirkhoffOrthogonal 𝕜 (u i) (u j)) ∧
        (∀ i : Fin (r + 1), IsBirkhoffOrthogonal 𝕜 (u i) w₁ ∧ IsBirkhoffOrthogonal 𝕜 (u i) w₂) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun _ ↦ u₀, rfl, fun _ ↦ hu₀, fun i j hij ↦ ?_, fun _ ↦ ⟨horth₁, horth₂⟩⟩
    exact absurd hij (by omega)
  | succ r ih =>
    intro hdim
    obtain ⟨u, hu_last, hu_ne, hu_chain, hu_w⟩ := ih (by omega)
    let M : Submodule 𝕜 X := Submodule.span 𝕜 (insert w₁ (Set.range u))
    have : FiniteDimensional 𝕜 M :=
      FiniteDimensional.span_of_finite 𝕜 ((Set.finite_range u).insert w₁)
    have hM_fin : Module.finrank 𝕜 M ≤ r + 2 := by
      classical
      let s : Finset X := insert w₁ (Finset.image u Finset.univ)
      have hs_eq : (s : Set X) = insert w₁ (Set.range u) := by
        ext v
        simp [s]
      have hcard : s.card ≤ r + 2 := by
        calc
          s.card ≤ (Finset.image u Finset.univ).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ : Finset (Fin (r + 1))).card + 1 := by
            gcongr
            exact Finset.card_image_le
          _ = r + 2 := by simp
      calc
        Module.finrank 𝕜 M = Module.finrank 𝕜 (Submodule.span 𝕜 (s : Set X)) := by rw [hs_eq]
        _ ≤ s.card := finrank_span_finset_le_card (R := 𝕜) s
        _ ≤ r + 2 := hcard
    have hM_lt : M < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (lt_of_le_of_lt hM_fin hdim)
    have hM_ne : M ≠ ⊤ := hM_lt.ne
    obtain ⟨z, hzM⟩ : ∃ z : X, z ∉ M := by
      by_contra! hall
      exact hM_ne (eq_top_iff.mpr fun v _ ↦ hall v)
    obtain ⟨g, x_new, hg_norm, hx_norm, hgx, hgM, _⟩ :=
      exists_norm_attaining_annihilator_of_finiteDimensional hzM
    have hx_ne : x_new ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    have hg_dual : g ∈ TauCeti.dualitySet 𝕜 x_new := by
      rw [TauCeti.mem_dualitySet_iff, hx_norm, hg_norm, hgx]
      exact ⟨by norm_num, rfl⟩
    have hw₁M : w₁ ∈ M := Submodule.subset_span (Set.mem_insert w₁ _)
    have hu₀M : u₀ ∈ M := by
      rw [← hu_last]
      exact Submodule.subset_span (Set.mem_insert_of_mem w₁ ⟨Fin.last r, rfl⟩)
    have hw₂M : w₂ ∈ M := by
      have hsub : Submodule.span 𝕜 ({u₀, w₁} : Set X) ≤ M := by
        rw [Submodule.span_le]
        intro v hv
        rcases hv with rfl | rfl
        · exact hu₀M
        · exact hw₁M
      exact hsub hw₂_span
    let u' : Fin (r + 2) → X := Fin.cons x_new u
    refine ⟨u', ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp [u']
      rw [← Fin.succ_last, Fin.cons_succ]
      exact hu_last
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact hx_ne
      · exact hu_ne i'
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl 0)
        | succ j' =>
          refine isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨g, hg_dual, ?_⟩
          exact hgM (u j') (Submodule.subset_span (Set.mem_insert_of_mem w₁ ⟨j', rfl⟩))
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' => exact hu_chain i' j' (Fin.succ_lt_succ_iff.mp hij)
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine ⟨isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨g, hg_dual, hgM w₁ hw₁M⟩,
          isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨g, hg_dual, hgM w₂ hw₂M⟩⟩
      · exact hu_w i'

private lemma linearIndependent_dualityMap_of_chain {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSmoothNorm X] {m : ℕ} (x : Fin m → ℙ 𝕜 X)
    (hchain : ∀ i j : Fin m, i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) :
    LinearIndependent 𝕜 (fun i : Fin m ↦ dualityMap 𝕜 (x i).rep) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  by_contra hci
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hs_ne : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  let i₀ : Fin m := s.max' hs_ne
  have hi₀_mem : i₀ ∈ s := Finset.max'_mem s hs_ne
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have heval : (∑ j : Fin m, c j • dualityMap 𝕜 (x j).rep) (x i₀).rep = 0 := by
    rw [hsum, zero_apply]
  rw [_root_.sum_apply] at heval
  have hterm : ∑ j : Fin m, (c j • dualityMap 𝕜 (x j).rep) (x i₀).rep =
      c i₀ * (‖(x i₀).rep‖ : 𝕜) ^ 2 := by
    rw [Finset.sum_eq_single i₀]
    · simp [dualityMap_apply_self]
    · intro j _ hji₀
      rcases lt_or_gt_of_ne hji₀ with hlt | hgt
      · have hadj := hchain j i₀ hlt
        rw [diOrthograph_adj, isBirkhoffOrthogonal_iff_exists_dualitySet] at hadj
        obtain ⟨f, hf, hfx⟩ := hadj
        rw [eq_dualityMap_of_mem_dualitySet hf] at hfx
        simp [hfx]
      · have hcj : c j = 0 := by
          by_contra hc_ne
          have hle : j ≤ i₀ := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc_ne⟩)
          exact (not_le_of_gt hgt) hle
        simp [hcj]
    · intro hmem
      exact (hmem (Finset.mem_univ i₀)).elim
  rw [hterm, mul_eq_zero] at heval
  rcases heval with hc0 | hnorm0
  · exact hci₀ hc0
  · have hnorm' : (‖(x i₀).rep‖ : 𝕜) = 0 := sq_eq_zero_iff.mp hnorm0
    have hnorm'' : ‖(x i₀).rep‖ = 0 := RCLike.ofReal_eq_zero.mp hnorm'
    exact (x i₀).rep_ne_zero (norm_eq_zero.mp hnorm'')

private lemma not_exists_smooth_chain_of_isSmoothNorm {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [FiniteDimensional 𝕜 X] [IsSmoothNorm X] :
    ¬ ∃ (x : Fin (Module.finrank 𝕜 X - 1) → ℙ 𝕜 X) (y y' : ℙ 𝕜 X),
        y ≠ y' ∧
        (∀ i j : Fin (Module.finrank 𝕜 X - 1), i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) ∧
        (∀ i : Fin (Module.finrank 𝕜 X - 1),
          (diOrthograph 𝕜 X).Adj (x i) y ∧ (diOrthograph 𝕜 X).Adj (x i) y') := by
  set n : ℕ := Module.finrank 𝕜 X
  rintro ⟨x, y, y', hyy', hchain, hdom⟩
  let f : Fin (n - 1) → StrongDual 𝕜 X := fun i ↦ dualityMap 𝕜 (x i).rep
  have hf_li : LinearIndependent 𝕜 f := linearIndependent_dualityMap_of_chain x hchain
  let T : X →ₗ[𝕜] (Fin (n - 1) → 𝕜) :=
    { toFun := fun v i ↦ f i v
      map_add' := fun u v ↦ funext fun i ↦ map_add (f i) u v
      map_smul' := fun c v ↦ funext fun i ↦ by simp }
  have hT_range : LinearMap.range T = ⊤ := by
    by_contra hne
    let Q := (Fin (n - 1) → 𝕜) ⧸ LinearMap.range T
    have hQ_nt : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    have hQ_pos : 0 < Module.finrank 𝕜 Q := Module.finrank_pos
    let bQ := Module.finBasis 𝕜 Q
    let α₀ : Q →ₗ[𝕜] 𝕜 := bQ.coord ⟨0, hQ_pos⟩
    have hα₀ : α₀ (bQ ⟨0, hQ_pos⟩) ≠ 0 := by simp [α₀]
    let α : (Fin (n - 1) → 𝕜) →ₗ[𝕜] 𝕜 := α₀.comp (LinearMap.range T).mkQ
    have hα_ne : α ≠ 0 := fun h0 ↦ hα₀ <| by
      obtain ⟨w, hw⟩ := (LinearMap.range T).mkQ_surjective (bQ ⟨0, hQ_pos⟩)
      have hw0 : α w = 0 := by simp [h0]
      change α₀ ((LinearMap.range T).mkQ w) = 0 at hw0
      rwa [hw] at hw0
    let c : Fin (n - 1) → 𝕜 := fun i ↦ α (Pi.single i 1)
    have hc_ne : c ≠ 0 := fun hc0 ↦ hα_ne <| by
      apply LinearMap.ext
      intro v
      have hv : v = ∑ i : Fin (n - 1), v i • Pi.single i (1 : 𝕜) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        α v = α (∑ i, v i • Pi.single i (1 : 𝕜)) := by rw [← hv]
        _ = ∑ i, v i * c i := by simp [c, map_sum, map_smul, smul_eq_mul]
        _ = 0 := by simp [hc0]
    have hsum0 : ∑ i : Fin (n - 1), c i • f i = 0 := by
      ext v
      rw [_root_.sum_apply]
      have hTv : α (T v) = 0 := by
        change α₀ ((LinearMap.range T).mkQ (T v)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mpr ⟨v, rfl⟩,
          map_zero]
      have hv : T v = ∑ i : Fin (n - 1), T v i • Pi.single i (1 : 𝕜) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        ∑ i : Fin (n - 1), (c i • f i) v = ∑ i : Fin (n - 1), T v i * c i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [T, mul_comm]
        _ = α (T v) := by
          conv_rhs => rw [hv]
          simp [c, map_sum, map_smul, smul_eq_mul]
        _ = 0 := hTv
    have hcoeff0 := Fintype.linearIndependent_iff.mp hf_li c hsum0
    exact hc_ne (funext hcoeff0)
  have hn_pos : 1 ≤ n := by
    have : Nontrivial X := ⟨⟨y.rep, 0, y.rep_ne_zero⟩⟩
    exact Module.finrank_pos
  have hker_dim : Module.finrank 𝕜 (LinearMap.ker T) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [hT_range, finrank_top, Module.finrank_fin_fun] at hrk
    change (n - 1) + Module.finrank 𝕜 (LinearMap.ker T) = n at hrk
    omega
  have hy_mem : y.rep ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    ext i
    have hadj := (hdom i).1
    rw [diOrthograph_adj, isBirkhoffOrthogonal_iff_exists_dualitySet] at hadj
    obtain ⟨g, hg, hgy⟩ := hadj
    rw [eq_dualityMap_of_mem_dualitySet hg] at hgy
    exact hgy
  have hy'_mem : y'.rep ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    ext i
    have hadj := (hdom i).2
    rw [diOrthograph_adj, isBirkhoffOrthogonal_iff_exists_dualitySet] at hadj
    obtain ⟨g, hg, hgy'⟩ := hadj
    rw [eq_dualityMap_of_mem_dualitySet hg] at hgy'
    exact hgy'
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hker_dim
    (by simpa [Subtype.ext_iff] using y'.rep_ne_zero : (⟨y'.rep, hy'_mem⟩ : LinearMap.ker T) ≠ 0)
    ⟨y.rep, hy_mem⟩
  have hc_val : c • y'.rep = y.rep := congrArg Subtype.val hc
  apply hyy'
  rw [← y.mk_rep, ← y'.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨c, hc_val⟩

/-- A finite-dimensional normed space `X` over `𝕜 ∈ {ℝ, ℂ}` with `2 ≤ Module.finrank 𝕜 X` fails
to have a smooth norm if and only if there exist a directed chain `x₀ → ⋯ → x_{n-2}` of length
`n - 1` (`n = Module.finrank 𝕜 X`) in `diOrthograph 𝕜 X` and two distinct lines `y ≠ y'` dominated
by every `xᵢ`. -/
theorem not_isSmoothNorm_iff_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [FiniteDimensional 𝕜 X] (hdim : 2 ≤ Module.finrank 𝕜 X) :
    ¬ IsSmoothNorm X ↔
      ∃ (x : Fin (Module.finrank 𝕜 X - 1) → ℙ 𝕜 X) (y y' : ℙ 𝕜 X),
        y ≠ y' ∧
        (∀ i j : Fin (Module.finrank 𝕜 X - 1), i < j → (diOrthograph 𝕜 X).Adj (x i) (x j)) ∧
        (∀ i : Fin (Module.finrank 𝕜 X - 1),
          (diOrthograph 𝕜 X).Adj (x i) y ∧ (diOrthograph 𝕜 X).Adj (x i) y') := by
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  set n : ℕ := Module.finrank 𝕜 X
  refine ⟨fun hns ↦ ?_, fun hex hsm ↦ not_exists_smooth_chain_of_isSmoothNorm hex⟩
  rw [isSmoothNorm_iff_forall_dualitySet_subsingleton 𝕜] at hns
  push Not at hns
  obtain ⟨v₀, hv₀⟩ := hns
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    subst h0
    exact hv₀.not_subsingleton (by rw [TauCeti.dualitySet_zero]; exact Set.subsingleton_singleton)
  let u₀ : X := ((‖v₀‖⁻¹ : ℝ) : 𝕜) • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    dsimp [u₀]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hv₀_pos.le),
      inv_mul_cancel₀ hv₀_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  have hu₀_nsub : ¬ (TauCeti.dualitySet 𝕜 u₀).Subsingleton := by
    intro hsub
    apply hv₀.not_subsingleton
    have hv₀_eq : v₀ = ((‖v₀‖ : ℝ) : 𝕜) • u₀ := by
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      dsimp [u₀]
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hv₀_pos.ne', RCLike.ofReal_one,
        one_smul]
    rw [hv₀_eq, TauCeti.dualitySet_smul]
    intro f₁ hf₁ f₂ hf₂
    rcases Set.mem_smul_set.mp hf₁ with ⟨g₁, hg₁, rfl⟩
    rcases Set.mem_smul_set.mp hf₂ with ⟨g₂, hg₂, rfl⟩
    rw [hsub hg₁ hg₂]
  obtain ⟨g, hg_mem, g', hg'_mem, hgg'⟩ := Set.not_subsingleton_iff.mp hu₀_nsub
  have hg_eval : g u₀ = 1 := by
    have h1 := (TauCeti.mem_dualitySet_iff.mp hg_mem).1
    rw [hu₀_norm] at h1
    simpa using h1
  have hg'_eval : g' u₀ = 1 := by
    have h1 := (TauCeti.mem_dualitySet_iff.mp hg'_mem).1
    rw [hu₀_norm] at h1
    simpa using h1
  have hw₁_ex : ∃ w₁ : X, g w₁ = 0 ∧ g' w₁ ≠ 0 := by
    by_contra! hall
    apply hgg'
    ext z
    have hz_ker : g (z - g z • u₀) = 0 := by simp [hg_eval]
    have hz_ker' := hall (z - g z • u₀) hz_ker
    rw [map_sub, map_smul, smul_eq_mul, hg'_eval, mul_one, sub_eq_zero] at hz_ker'
    exact hz_ker'.symm
  obtain ⟨w₁, hgw₁, hg'w₁⟩ := hw₁_ex
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hg'w₁ (by simp [h0])
  let w₂ : X := g' w₁ • u₀ - w₁
  have hgw₂ : g w₂ = g' w₁ := by
    dsimp [w₂]
    rw [map_sub, map_smul, smul_eq_mul, hg_eval, mul_one, hgw₁, sub_zero]
  have hg'w₂ : g' w₂ = 0 := by
    dsimp [w₂]
    rw [map_sub, map_smul, smul_eq_mul, hg'_eval, mul_one, sub_self]
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hg'w₁ (by rw [← hgw₂, h0, map_zero])
  have hw₂_span : w₂ ∈ Submodule.span 𝕜 ({u₀, w₁} : Set X) := by
    refine Submodule.sub_mem _ ?_ (Submodule.subset_span (by simp))
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have horth₁ : IsBirkhoffOrthogonal 𝕜 u₀ w₁ :=
    isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨g, hg_mem, hgw₁⟩
  have horth₂ : IsBirkhoffOrthogonal 𝕜 u₀ w₂ :=
    isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨g', hg'_mem, hg'w₂⟩
  let r : ℕ := n - 2
  have hr1 : r + 1 = n - 1 := by omega
  have hr2 : r + 2 ≤ n := by omega
  obtain ⟨u, _, hu_ne, hu_chain, hu_w⟩ :=
    exists_smooth_nonuniq_chain u₀ w₁ w₂ hu₀_ne hw₁_ne hw₂_span horth₁ horth₂ r hr2
  let x : Fin (n - 1) → ℙ 𝕜 X := fun i ↦
    Projectivization.mk 𝕜 (u (i.cast hr1.symm)) (hu_ne _)
  let y : ℙ 𝕜 X := Projectivization.mk 𝕜 w₁ hw₁_ne
  let y' : ℙ 𝕜 X := Projectivization.mk 𝕜 w₂ hw₂_ne
  refine ⟨x, y, y', fun hy_eq ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 w₁ w₂ hw₁_ne hw₂_ne).mp hy_eq
    have h0 : g w₁ = a * g w₂ := by rw [← ha, map_smul, smul_eq_mul]
    rw [hgw₁, hgw₂, eq_comm, mul_eq_zero] at h0
    rcases h0 with rfl | hg0
    · simp at ha
      exact hw₁_ne ha.symm
    · exact hg'w₁ hg0
  · rw [diOrthograph_adj_mk]
    exact hu_chain _ _ hij
  · refine ⟨?_, ?_⟩ <;> rw [diOrthograph_adj_mk]
    · exact (hu_w _).1
    · exact (hu_w _).2

/-- Di-orthograph isomorphisms from a finite-dimensional normed space of dimension at least `2`
preserve and reflect smoothness of the norm. -/
theorem isSmoothNorm_iff_of_diOrthograph_iso {𝕜₁ 𝕜₂ X Y : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    [NormedAddCommGroup X] [NormedSpace 𝕜₁ X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜₁ X]
    [FiniteDimensional 𝕜₁ X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜₂ Y]
    (hdim : 2 ≤ Module.finrank 𝕜₁ X)
    (T : (diOrthograph 𝕜₁ X).Iso (diOrthograph 𝕜₂ Y)) :
    IsSmoothNorm X ↔ IsSmoothNorm Y := by
  have : FiniteDimensional 𝕜₂ Y := (finiteDimensional_iff_of_diOrthograph_iso T).mp ‹_›
  have hfin_eq : Module.finrank 𝕜₁ X = Module.finrank 𝕜₂ Y := finrank_eq_of_diOrthograph_iso T
  have hdimY : 2 ≤ Module.finrank 𝕜₂ Y := hfin_eq ▸ hdim
  rw [← not_iff_not, not_isSmoothNorm_iff_diOrthograph hdim,
    not_isSmoothNorm_iff_diOrthograph hdimY]
  let e : Fin (Module.finrank 𝕜₁ X - 1) ≃ Fin (Module.finrank 𝕜₂ Y - 1) :=
    finCongr (by rw [hfin_eq])
  constructor
  · rintro ⟨x, y, y', hyy', hchain, hdom⟩
    refine ⟨fun i ↦ T (x (e.symm i)), T y, T y', fun h ↦ hyy' (T.injective h),
      fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · exact T.map_rel_iff.mpr (hchain _ _ hij)
    · exact ⟨T.map_rel_iff.mpr (hdom _).1, T.map_rel_iff.mpr (hdom _).2⟩
  · rintro ⟨x, y, y', hyy', hchain, hdom⟩
    refine ⟨fun i ↦ T.symm (x (e i)), T.symm y, T.symm y', fun h ↦ hyy' (T.symm.injective h),
      fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · exact T.symm.map_rel_iff.mpr (hchain _ _ hij)
    · exact ⟨T.symm.map_rel_iff.mpr (hdom _).1, T.symm.map_rel_iff.mpr (hdom _).2⟩

end SmoothnessRecognition

/-! ### Strict Convexity Characterization via Out-Neighborhoods -/

section StrictConvexityRecognition

private lemma rclike_eq_one_of_norm_le_one_re_eq_one {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hnorm : ‖z‖ ≤ 1) (hre : RCLike.re z = 1) : z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [RCLike.norm_sq_eq_def, hre] at hsq
  have him_sq : RCLike.im z ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have him : RCLike.im z = 0 := sq_eq_zero_iff.mp him_sq
  apply RCLike.ext <;> simp [hre, him]

private lemma exists_mul_of_common_ker_finrank_two {𝕜 Y : Type*} [Field 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] [FiniteDimensional 𝕜 Y] (hY : Module.finrank 𝕜 Y = 2)
    (f g : Y →ₗ[𝕜] 𝕜) {u₁ u₂ w : Y} (hw : w ≠ 0) (hfu₁ : f u₁ = 1) (hgu₂ : g u₂ = 1)
    (hfw : f w = 0) (hgw : g w = 0) :
    ∃ μ : 𝕜, ∀ z : Y, g z = μ * f z := by
  have hf_range : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨c • u₁, by simp [hfu₁]⟩
  have hg_range : LinearMap.range g = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨c • u₂, by simp [hgu₂]⟩
  have hf_ker : Module.finrank 𝕜 (LinearMap.ker f) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [hf_range, finrank_top, Module.finrank_self, hY] at hrk
    omega
  have hg_ker : Module.finrank 𝕜 (LinearMap.ker g) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker g
    rw [hg_range, finrank_top, Module.finrank_self, hY] at hrk
    omega
  have hker_eq : LinearMap.ker f = LinearMap.ker g := by
    have hspan_f : Submodule.span 𝕜 {w} = LinearMap.ker f :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hfw)
        (by rw [finrank_span_singleton hw, hf_ker])
    have hspan_g : Submodule.span 𝕜 {w} = LinearMap.ker g :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hgw)
        (by rw [finrank_span_singleton hw, hg_ker])
    exact hspan_f.symm.trans hspan_g
  refine ⟨g u₂ / f u₂, fun z ↦ ?_⟩
  by_cases hfu₂ : f u₂ = 0
  · have hu₂_ker : u₂ ∈ LinearMap.ker f := hfu₂
    rw [hker_eq] at hu₂_ker
    have h0 : g u₂ = 0 := hu₂_ker
    rw [hgu₂] at h0
    exact absurd h0 one_ne_zero
  · have hdiff : z - (f z / f u₂) • u₂ ∈ LinearMap.ker f := by
      change f (z - (f z / f u₂) • u₂) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu₂, sub_self]
    rw [hker_eq] at hdiff
    have h0 : g (z - (f z / f u₂) • u₂) = 0 := hdiff
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    rw [h0]
    ring

private lemma injective_outNeighborSet_of_strictConvexSpace {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] :
    Function.Injective (diOrthograph 𝕜 X).outNeighborSet := by
  intro p q hN
  by_contra hpq
  let u₁ : X := ((‖p.rep‖⁻¹ : ℝ) : 𝕜) • p.rep
  let u₂ : X := ((‖q.rep‖⁻¹ : ℝ) : 𝕜) • q.rep
  have hp_pos : 0 < ‖p.rep‖ := norm_pos_iff.mpr p.rep_ne_zero
  have hq_pos : 0 < ‖q.rep‖ := norm_pos_iff.mpr q.rep_ne_zero
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne']
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp [u₂]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hq_pos.le),
      inv_mul_cancel₀ hq_pos.ne']
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁_norm]; exact one_ne_zero)
  have hu₂_ne : u₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₂_norm]; exact one_ne_zero)
  have hp_mk : Projectivization.mk 𝕜 u₁ hu₁_ne = p := by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨((‖p.rep‖⁻¹ : ℝ) : 𝕜), rfl⟩
  have hq_mk : Projectivization.mk 𝕜 u₂ hu₂_ne = q := by
    rw [← q.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨((‖q.rep‖⁻¹ : ℝ) : 𝕜), rfl⟩
  have hli : LinearIndependent 𝕜 ![u₁, u₂] := by
    have hpair := (Projectivization.linearIndependent_pair_iff_ne (D := p) (D' := q)).mpr hpq
    have hsc₁ : ((‖p.rep‖⁻¹ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero hp_pos.ne')
    have hsc₂ : ((‖q.rep‖⁻¹ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero hq_pos.ne')
    rw [Fintype.linearIndependent_iff] at hpair ⊢
    intro c hc i
    have hc' : (c 0 * ((‖p.rep‖⁻¹ : ℝ) : 𝕜)) • p.rep + (c 1 * ((‖q.rep‖⁻¹ : ℝ) : 𝕜)) • q.rep =
        0 := by
      rw [mul_smul, mul_smul]
      have hc2 := hc
      rw [Fin.sum_univ_two] at hc2
      exact hc2
    have hzero := hpair (fun j ↦ if j = 0 then c 0 * ((‖p.rep‖⁻¹ : ℝ) : 𝕜)
      else c 1 * ((‖q.rep‖⁻¹ : ℝ) : 𝕜)) (by rw [Fin.sum_univ_two]; simpa using hc')
    fin_cases i
    · have h0 := hzero 0
      simp only [↓reduceIte, mul_eq_zero] at h0
      exact h0.resolve_right hsc₁
    · have h1 := hzero 1
      simp only [Fin.reduceEq, ↓reduceIte, mul_eq_zero] at h1
      exact h1.resolve_right hsc₂
  let Y : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range ![u₁, u₂])
  have : FiniteDimensional 𝕜 Y := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hY_fin : Module.finrank 𝕜 Y = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨f, hf_norm, hf_u₁⟩ := exists_dual_vector 𝕜 u₁ (by rw [hu₁_norm]; exact one_ne_zero)
  have hf_u₁' : f u₁ = 1 := by simpa [hu₁_norm] using hf_u₁
  have hf_dual : f ∈ TauCeti.dualitySet 𝕜 u₁ :=
    TauCeti.mem_dualitySet_iff.mpr ⟨hf_u₁'.trans (by simp [hu₁_norm]), by rw [hf_norm, hu₁_norm]⟩
  let fY : Y →ₗ[𝕜] 𝕜 := f.toLinearMap.comp Y.subtype
  have hu₁Y : u₁ ∈ Y := Submodule.subset_span ⟨0, rfl⟩
  have hu₂Y : u₂ ∈ Y := Submodule.subset_span ⟨1, rfl⟩
  have hfY_range : LinearMap.range fY = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨c • ⟨u₁, hu₁Y⟩, by simp [fY, hf_u₁']⟩
  have hfY_ker : Module.finrank 𝕜 (LinearMap.ker fY) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker fY
    rw [hfY_range, finrank_top, Module.finrank_self, hY_fin] at hrk
    change 1 + Module.finrank 𝕜 (LinearMap.ker fY) = 2 at hrk
    omega
  have hker_pos : 0 < Module.finrank 𝕜 (LinearMap.ker fY) := by rw [hfY_ker]; exact zero_lt_one
  have : Nontrivial (LinearMap.ker fY) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨w_ker, hw_ker⟩ := exists_ne (0 : LinearMap.ker fY)
  let w : X := (w_ker : Y).1
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_ker (Subtype.ext (Subtype.ext h0))
  have hwY : w ∈ Y := (w_ker : Y).2
  have hfw : f w = 0 := w_ker.2
  have hpw : Projectivization.mk 𝕜 w hw_ne ∈ (diOrthograph 𝕜 X).outNeighborSet p := by
    rw [Digraph.mem_outNeighborSet_iff, ← hp_mk, diOrthograph_adj_mk,
      isBirkhoffOrthogonal_iff_exists_dualitySet]
    exact ⟨f, hf_dual, hfw⟩
  have hqw : Projectivization.mk 𝕜 w hw_ne ∈ (diOrthograph 𝕜 X).outNeighborSet q := hN ▸ hpw
  rw [Digraph.mem_outNeighborSet_iff, ← hq_mk, diOrthograph_adj_mk,
    isBirkhoffOrthogonal_iff_exists_dualitySet] at hqw
  obtain ⟨g, hg_dual, hgw⟩ := hqw
  obtain ⟨hg_u₂, hg_norm⟩ := TauCeti.mem_dualitySet_iff.mp hg_dual
  have hg_u₂' : g u₂ = 1 := by
    rw [hu₂_norm] at hg_u₂
    simpa using hg_u₂
  have hg_norm' : ‖g‖ = 1 := by rwa [hu₂_norm] at hg_norm
  let gY : Y →ₗ[𝕜] 𝕜 := g.toLinearMap.comp Y.subtype
  have hfgY : ∃ μ : 𝕜, ∀ z : Y, g z = μ * f z :=
    exists_mul_of_common_ker_finrank_two hY_fin fY gY (u₁ := ⟨u₁, hu₁Y⟩) (u₂ := ⟨u₂, hu₂Y⟩)
      (w := ⟨w, hwY⟩) (fun h0 ↦ hw_ne (congrArg Subtype.val h0)) hf_u₁' hg_u₂' hfw hgw
  obtain ⟨μ, hμ⟩ := hfgY
  have hμ_val : μ * f u₂ = 1 := by
    have h := hμ ⟨u₂, hu₂Y⟩
    rw [hg_u₂'] at h
    exact h.symm
  have hμ_norm : ‖μ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have hle : ‖μ‖ = ‖g u₁‖ := by
        have h := hμ ⟨u₁, hu₁Y⟩
        rw [hf_u₁', mul_one] at h
        rw [h]
      rw [hle]
      simpa [hg_norm', hu₁_norm] using g.le_opNorm u₁
    · have hle : (1 : ℝ) = ‖μ * f u₂‖ := by rw [hμ_val, norm_one]
      have hle2 : ‖μ * f u₂‖ ≤ ‖μ‖ * 1 := by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg μ)
        simpa [hf_norm, hu₂_norm] using f.le_opNorm u₂
      linarith
  let u₂' : X := μ • u₂
  have hu₂'_norm : ‖u₂'‖ = 1 := by
    dsimp [u₂']
    rw [norm_smul, hμ_norm, hu₂_norm, mul_one]
  have hfu₂' : f u₂' = 1 := by
    dsimp [u₂']
    rw [map_smul, smul_eq_mul]
    exact hμ_val
  have hne_u : u₁ ≠ u₂' := by
    intro heq
    apply hpq
    rw [← hp_mk, ← hq_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨μ, heq.symm⟩
  have hadd_norm : ‖u₁ + u₂'‖ = 2 := by
    refine le_antisymm ((norm_add_le u₁ u₂').trans (by rw [hu₁_norm, hu₂'_norm]; norm_num)) ?_
    have hop := f.le_opNorm (u₁ + u₂')
    rw [map_add, hf_u₁', hfu₂', hf_norm, one_mul,
      show (1 : 𝕜) + 1 = (2 : ℕ) by norm_num, norm_natCast] at hop
    norm_num at hop
    exact hop
  have heq_sc := eq_of_norm_eq_of_norm_add_eq (hu₁_norm.trans hu₂'_norm.symm)
    (hadd_norm.trans (by rw [hu₁_norm, hu₂'_norm]; norm_num))
  exact hne_u heq_sc

private lemma strictConvexSpace_of_injective_outNeighborSet {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (hinj : Function.Injective (diOrthograph 𝕜 X).outNeighborSet) :
    StrictConvexSpace ℝ X := by
  refine StrictConvexSpace.of_norm_add_ne_two fun {u v} hu hv huv hsum ↦ ?_
  have hsum_ne : ‖u + v‖ ≠ 0 := by rw [hsum]; norm_num
  obtain ⟨h, hh_norm, hh_uv⟩ := exists_dual_vector 𝕜 (u + v) hsum_ne
  have hh_uv' : h (u + v) = 2 := by
    rw [hh_uv, hsum]
    norm_cast
  have hhu_norm : ‖h u‖ ≤ 1 := by simpa [hh_norm, hu] using h.le_opNorm u
  have hhv_norm : ‖h v‖ ≤ 1 := by simpa [hh_norm, hv] using h.le_opNorm v
  have hhu_re : RCLike.re (h u) ≤ 1 := (RCLike.re_le_norm (h u)).trans hhu_norm
  have hhv_re : RCLike.re (h v) ≤ 1 := (RCLike.re_le_norm (h v)).trans hhv_norm
  have hre_sum : RCLike.re (h u) + RCLike.re (h v) = 2 := by
    simpa using congrArg RCLike.re hh_uv'
  have hhu : h u = 1 := rclike_eq_one_of_norm_le_one_re_eq_one hhu_norm (by linarith)
  have hhv : h v = 1 := rclike_eq_one_of_norm_le_one_re_eq_one hhv_norm (by linarith)
  let z₁ : X := ((1 / 3 : ℝ) : 𝕜) • u + ((2 / 3 : ℝ) : 𝕜) • v
  let z₂ : X := ((2 / 3 : ℝ) : 𝕜) • u + ((1 / 3 : ℝ) : 𝕜) • v
  have hhz₁ : h z₁ = 1 := by
    dsimp [z₁]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hhu, hhv, mul_one, mul_one,
      ← RCLike.ofReal_add]
    norm_num
  have hhz₂ : h z₂ = 1 := by
    dsimp [z₂]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hhu, hhv, mul_one, mul_one,
      ← RCLike.ofReal_add]
    norm_num
  have hz₁_norm : ‖z₁‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        ‖z₁‖ ≤ ‖((1 / 3 : ℝ) : 𝕜) • u‖ + ‖((2 / 3 : ℝ) : 𝕜) • v‖ := norm_add_le _ _
        _ = 1 := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num), hu, hv]
          norm_num
    · simpa [hhz₁, hh_norm] using h.le_opNorm z₁
  have hz₂_norm : ‖z₂‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        ‖z₂‖ ≤ ‖((2 / 3 : ℝ) : 𝕜) • u‖ + ‖((1 / 3 : ℝ) : 𝕜) • v‖ := norm_add_le _ _
        _ = 1 := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num), hu, hv]
          norm_num
    · simpa [hhz₂, hh_norm] using h.le_opNorm z₂
  have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₁_norm]; exact one_ne_zero)
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₂_norm]; exact one_ne_zero)
  have hpair_eq : ∀ {a b : ℝ}, 0 < a → 0 < b → a + b = 1 →
      ‖(a : 𝕜) • u + (b : 𝕜) • v‖ = 1 →
      ∀ f ∈ TauCeti.dualitySet 𝕜 ((a : 𝕜) • u + (b : 𝕜) • v),
        (f : StrongDual 𝕜 X) u = 1 ∧ (f : StrongDual 𝕜 X) v = 1 := by
    intro a b ha hb hab hnorm f hf
    obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
    rw [hnorm] at hfx hfn
    have hfn' : ‖f‖ = 1 := by simpa using hfn
    have hfx' : f ((a : 𝕜) • u + (b : 𝕜) • v) = 1 := by simpa using hfx
    have hfu_le : ‖f u‖ ≤ 1 := by simpa [hfn', hu] using f.le_opNorm u
    have hfv_le : ‖f v‖ ≤ 1 := by simpa [hfn', hv] using f.le_opNorm v
    have hre : a * RCLike.re (f u) + b * RCLike.re (f v) = 1 := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfx'
      have hre' := congrArg RCLike.re hfx'
      simpa using hre'
    have hre_u_le : RCLike.re (f u) ≤ 1 := (RCLike.re_le_norm (f u)).trans hfu_le
    have hre_v_le : RCLike.re (f v) ≤ 1 := (RCLike.re_le_norm (f v)).trans hfv_le
    have ha_zero : a * (1 - RCLike.re (f u)) = 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hre_u_le),
        mul_nonneg hb.le (sub_nonneg.mpr hre_v_le)]
    have hb_zero : b * (1 - RCLike.re (f v)) = 0 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hre_u_le),
        mul_nonneg hb.le (sub_nonneg.mpr hre_v_le)]
    have hre_u : RCLike.re (f u) = 1 := by
      linarith [(mul_eq_zero.mp ha_zero).resolve_left ha.ne']
    have hre_v : RCLike.re (f v) = 1 := by
      linarith [(mul_eq_zero.mp hb_zero).resolve_left hb.ne']
    exact ⟨rclike_eq_one_of_norm_le_one_re_eq_one hfu_le hre_u,
      rclike_eq_one_of_norm_le_one_re_eq_one hfv_le hre_v⟩
  have hdual_eq : TauCeti.dualitySet 𝕜 z₁ = TauCeti.dualitySet 𝕜 z₂ := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfu, hfv⟩ := hpair_eq (by norm_num) (by norm_num) (by norm_num) hz₁_norm f hf
      have hfn : ‖f‖ = 1 := by simpa [hz₁_norm] using (TauCeti.mem_dualitySet_iff.mp hf).2
      refine TauCeti.mem_dualitySet_iff.mpr ⟨?_, by rw [hz₂_norm]; simpa using hfn⟩
      rw [hz₂_norm]
      dsimp [z₂]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfu, hfv, mul_one, mul_one,
        ← RCLike.ofReal_add]
      norm_num
    · intro hf
      obtain ⟨hfu, hfv⟩ := hpair_eq (by norm_num) (by norm_num) (by norm_num) hz₂_norm f hf
      have hfn : ‖f‖ = 1 := by simpa [hz₂_norm] using (TauCeti.mem_dualitySet_iff.mp hf).2
      refine TauCeti.mem_dualitySet_iff.mpr ⟨?_, by rw [hz₁_norm]; simpa using hfn⟩
      rw [hz₁_norm]
      dsimp [z₁]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfu, hfv, mul_one, mul_one,
        ← RCLike.ofReal_add]
      norm_num
  have hN_eq : (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 z₁ hz₁_ne) =
      (diOrthograph 𝕜 X).outNeighborSet (Projectivization.mk 𝕜 z₂ hz₂_ne) := by
    ext q
    rw [Digraph.mem_outNeighborSet_iff, Digraph.mem_outNeighborSet_iff, ← q.mk_rep,
      diOrthograph_adj_mk, diOrthograph_adj_mk, isBirkhoffOrthogonal_iff_exists_dualitySet,
      isBirkhoffOrthogonal_iff_exists_dualitySet, hdual_eq]
  have hp_eq := hinj hN_eq
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 z₁ z₂ hz₁_ne hz₂_ne).mp hp_eq
  have ha1 : a = 1 := by
    have hha := congrArg h ha
    rw [map_smul, smul_eq_mul, hhz₂, hhz₁, mul_one] at hha
    exact hha
  have hz_eq : z₂ = z₁ := by simpa [ha1] using ha
  have hdiff : z₂ - z₁ = ((1 / 3 : ℝ) : 𝕜) • (u - v) := by
    dsimp [z₁, z₂]
    have h23 : ((2 / 3 : ℝ) : 𝕜) = 2 / 3 := by push_cast; rfl
    have h13 : ((1 / 3 : ℝ) : 𝕜) = 1 / 3 := by push_cast; rfl
    rw [h23, h13]
    module
  rw [hz_eq, sub_self, eq_comm, smul_eq_zero] at hdiff
  rcases hdiff with h0 | huv0
  · exact absurd h0 (RCLike.ofReal_ne_zero.mpr (by norm_num))
  · exact huv (sub_eq_zero.mp huv0)

/-- A normed space `X` over `𝕜 ∈ {ℝ, ℂ}` is strictly convex over `ℝ` if and only if the
out-neighborhood map `p ↦ (diOrthograph 𝕜 X).outNeighborSet p` is injective on `ℙ 𝕜 X`. -/
theorem strictConvexSpace_iff_injective_outNeighborSet_diOrthograph {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    StrictConvexSpace ℝ X ↔ Function.Injective (diOrthograph 𝕜 X).outNeighborSet :=
  ⟨fun _ ↦ injective_outNeighborSet_of_strictConvexSpace,
    strictConvexSpace_of_injective_outNeighborSet⟩

end StrictConvexityRecognition

end Papers.arxiv_2109_09414
