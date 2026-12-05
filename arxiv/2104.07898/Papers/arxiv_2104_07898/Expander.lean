/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxu Cen, Jason Li, Danupon Nanongkai,
   Debmalya Panigrahi, Thatchaphol Saranurak, "Minimum Cuts in Directed Graphs via $\sqrt{n}$
   Max-Flows", arXiv:2104.07898, https://arxiv.org/abs/2104.07898. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GabberGalil
public import Papers.arxiv_2104_07898.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Constant-Degree Expander Construction (Section 3, Lemma `lem:expander`)

This module proves Lemma `lem:expander` (`main.tex:161-164`, citing Theorem 2.4 of
[Chuzhoy2019]) unconditionally under standard Lean axioms: for every `n : ℕ`, we construct an
explicit undirected graph `expanderGraph n : SimpleGraph (Fin n)` with every vertex of degree at
most `9`, edge expansion at least `expanderAlpha = 1 / 800 > 0`, and at most `9 * n` directed
edges.

The construction combines:
* the complete graph `⊤` on `Fin n` for `n ≤ 9` (degree `n - 1 ≤ 8`, expansion `≥ 1`), and
* for `n ≥ 10`, `k = ⌊√n⌋ ≥ 3`, the 8-permutation Margulis–Gabber–Galil graph on `k^2` core
  vertices (reusing the spectral gap `SimpleGraph.ggOp_inner_abs_le` from
  `PaperLib.Combinatorics.SpectralGraph.GabberGalil`) together with `n - k^2 ≤ 2k < k^2`
  distinct degree-`1` leaves attached one-to-one to core vertices, raising every core vertex's
  degree from `≤ 8` to `≤ 9`.

## Main definitions

* `Papers.arxiv_2104_07898.expanderAlpha`: universal expansion constant `1 / 800 > 0`.
* `Papers.arxiv_2104_07898.expanderGraph`: explicit degree-`≤ 9` expander on `Fin n`.

## Main results

* `Papers.arxiv_2104_07898.expanderGraph_degree_le`: every vertex has degree at most `9`.
* `Papers.arxiv_2104_07898.isExpander_expanderGraph`: `expanderGraph n` is an
  `expanderAlpha`-expander.
* `Papers.arxiv_2104_07898.lemma_expander`: bundled statement of Lemma `lem:expander`
  (`main.tex:161-164`).
-/

public section

namespace Papers.arxiv_2104_07898

/-- Universal expansion constant `α₀ = 1 / 800` for `expanderGraph`. (`main.tex:163`) -/
noncomputable def expanderAlpha : ℝ := 1 / 800

/-- Positivity of `expanderAlpha`. -/
theorem expanderAlpha_pos : (0 : ℝ) < expanderAlpha := by
  norm_num [expanderAlpha]

/-- Upper bound `expanderAlpha ≤ 1 / 800`. -/
theorem expanderAlpha_le : expanderAlpha ≤ 1 / 800 := by
  norm_num [expanderAlpha]

section GabberGalilCore

/-- Canonical bijection `Fin k ≃ ZMod k` for `NeZero k`. -/
@[expose] def finEquivZMod (k : ℕ) [NeZero k] : Fin k ≃ ZMod k where
  toFun i := (i.1 : ZMod k)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv x := ZMod.natCast_zmod_val x

/-- Canonical bijection `Fin (k * k) ≃ ZMod k × ZMod k` for `NeZero k`. -/
@[expose] def coreEquiv (k : ℕ) [NeZero k] : Fin (k * k) ≃ ZMod k × ZMod k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (finEquivZMod k) (finEquivZMod k))

/-- Simple undirected graph induced by the 8 Margulis–Gabber–Galil permutations on
`ZMod k × ZMod k`. -/
@[expose] def ggSimpleGraph (k : ℕ) : SimpleGraph (ZMod k × ZMod k) where
  Adj p q := p ≠ q ∧ ∃ i : Fin 8, SimpleGraph.ggPerm k i p = q
  symm := ⟨by
    rintro p q ⟨hne, i, rfl⟩
    refine ⟨hne.symm, SimpleGraph.ggInv i, ?_⟩
    rw [SimpleGraph.ggPerm_ggInv]
    exact (SimpleGraph.ggPerm k i).symm_apply_apply p⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelGGSimpleGraph (k : ℕ) :
    DecidableRel (ggSimpleGraph k).Adj :=
  fun p q => inferInstanceAs (Decidable (p ≠ q ∧ ∃ i : Fin 8, SimpleGraph.ggPerm k i p = q))

private theorem ggSimpleGraph_degree_le (k : ℕ) [NeZero k] (p : ZMod k × ZMod k) :
    (ggSimpleGraph k).degree p ≤ 8 := by
  rw [← (ggSimpleGraph k).card_neighborFinset_eq_degree]
  have hsub : (ggSimpleGraph k).neighborFinset p ⊆
      Finset.univ.image (fun i : Fin 8 => SimpleGraph.ggPerm k i p) := by
    intro q hq
    rw [SimpleGraph.mem_neighborFinset] at hq
    obtain ⟨_, i, rfl⟩ := hq
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  calc
    ((ggSimpleGraph k).neighborFinset p).card
        ≤ (Finset.univ.image (fun i : Fin 8 => SimpleGraph.ggPerm k i p)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
    _ = 8 := by simp

/-- Edge expansion of `ggSimpleGraph k` derived from `SimpleGraph.ggOp_inner_abs_le`. -/
private theorem isExpander_ggSimpleGraph (k : ℕ) [NeZero k] :
    IsExpander (ggSimpleGraph k) (1 / 400) := by
  rw [isExpander_iff]
  intro A
  set N : ℕ := Fintype.card (ZMod k × ZMod k)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  set a : ℕ := A.card
  set b : ℕ := (Finset.univ \ A).card
  have hab : a + b = N := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [a, b, N, add_comm] using h
  have habR : (a : ℝ) + (b : ℝ) = N := by exact_mod_cast hab
  set c : ℝ := (a : ℝ) / (N : ℝ)
  let fR : ZMod k × ZMod k → ℝ := fun p => (if p ∈ A then (1 : ℝ) else 0) - c
  let f : ZMod k × ZMod k → ℂ := fun p => (fR p : ℂ)
  have hsum_fR : ∑ p : ZMod k × ZMod k, fR p = 0 := by
    simp only [fR, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, c]
    change (a : ℝ) - (N : ℝ) * ((a : ℝ) / (N : ℝ)) = 0
    field_simp
    ring
  have hsum_f : ∑ p : ZMod k × ZMod k, f p = 0 := by
    simp only [f, ← Complex.ofReal_sum, hsum_fR, Complex.ofReal_zero]
  have hnorm_sq : ∑ p : ZMod k × ZMod k, ‖f p‖ ^ 2 = (a : ℝ) * (b : ℝ) / (N : ℝ) := by
    have h1 : ∀ p : ZMod k × ZMod k, ‖f p‖ ^ 2 = fR p * fR p := by
      intro p
      simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [h1]
    have h2 : ∑ p : ZMod k × ZMod k, fR p * fR p =
        (∑ p : ZMod k × ZMod k, (if p ∈ A then (1 : ℝ) else 0)) -
        2 * c * (∑ p : ZMod k × ZMod k, (if p ∈ A then (1 : ℝ) else 0)) +
        ∑ _p : ZMod k × ZMod k, c * c := by
      have hexp : ∀ p : ZMod k × ZMod k, fR p * fR p =
          (if p ∈ A then (1 : ℝ) else 0) - 2 * c * (if p ∈ A then (1 : ℝ) else 0) + c * c := by
        intro p
        dsimp only [fR]
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h2]
    have hA_sum : (∑ p : ZMod k × ZMod k, if p ∈ A then (1 : ℝ) else 0) = (a : ℝ) := by
      simp [a]
    rw [hA_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, c]
    change (a : ℝ) - 2 * ((a : ℝ) / (N : ℝ)) * (a : ℝ) +
      (N : ℝ) * ((a : ℝ) / (N : ℝ) * ((a : ℝ) / (N : ℝ))) = (a : ℝ) * (b : ℝ) / (N : ℝ)
    field_simp
    nlinarith [habR]
  set permCut : ℝ := ∑ p ∈ A, ∑ i : Fin 8, if SimpleGraph.ggPerm k i p ∉ A then (1 : ℝ) else 0
  have hinner_single : ∀ i : Fin 8,
      ∑ p : ZMod k × ZMod k, fR p * fR (SimpleGraph.ggPerm k i p) =
        (a : ℝ) * (b : ℝ) / (N : ℝ) -
          ∑ p ∈ A, if SimpleGraph.ggPerm k i p ∉ A then (1 : ℝ) else 0 := by
    intro i
    set σ := SimpleGraph.ggPerm k i
    have hsum_σ : ∑ p : ZMod k × ZMod k, (if σ p ∈ A then (1 : ℝ) else 0) = (a : ℝ) := by
      rw [Equiv.sum_comp σ (fun q => if q ∈ A then (1 : ℝ) else 0)]
      simp [a]
    have hA_sum : (∑ p : ZMod k × ZMod k, if p ∈ A then (1 : ℝ) else 0) = (a : ℝ) := by
      simp [a]
    have hexp : ∑ p : ZMod k × ZMod k, fR p * fR (σ p) =
        (∑ p : ZMod k × ZMod k, (if p ∈ A then (1 : ℝ) else 0) * (if σ p ∈ A then (1 : ℝ) else 0)) -
        c * (∑ p : ZMod k × ZMod k, if p ∈ A then (1 : ℝ) else 0) -
        c * (∑ p : ZMod k × ZMod k, if σ p ∈ A then (1 : ℝ) else 0) +
        ∑ _p : ZMod k × ZMod k, c * c := by
      have hp : ∀ p : ZMod k × ZMod k, fR p * fR (σ p) =
          (if p ∈ A then (1 : ℝ) else 0) * (if σ p ∈ A then (1 : ℝ) else 0) -
          c * (if p ∈ A then (1 : ℝ) else 0) -
          c * (if σ p ∈ A then (1 : ℝ) else 0) + c * c := by
        intro p
        dsimp only [fR]
        ring
      simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hprod_sum :
        (∑ p : ZMod k × ZMod k,
            (if p ∈ A then (1 : ℝ) else 0) * (if σ p ∈ A then (1 : ℝ) else 0)) =
          (a : ℝ) - ∑ p ∈ A, if σ p ∉ A then (1 : ℝ) else 0 := by
      have hsplit : ∀ p ∈ A, (if σ p ∈ A then (1 : ℝ) else 0) +
          (if σ p ∉ A then (1 : ℝ) else 0) = 1 := by
        intro p _
        by_cases hp : σ p ∈ A <;> simp [hp]
      have h1 : (∑ p : ZMod k × ZMod k,
          (if p ∈ A then (1 : ℝ) else 0) * (if σ p ∈ A then (1 : ℝ) else 0)) =
          ∑ p ∈ A, if σ p ∈ A then (1 : ℝ) else 0 := by
        calc
          ∑ p : ZMod k × ZMod k, (if p ∈ A then (1 : ℝ) else 0) * (if σ p ∈ A then (1 : ℝ) else 0)
              = ∑ p : ZMod k × ZMod k, if p ∈ A then (if σ p ∈ A then (1 : ℝ) else 0) else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                split_ifs <;> ring
          _ = ∑ p ∈ A, if σ p ∈ A then (1 : ℝ) else 0 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      have htot : (∑ p ∈ A, if σ p ∈ A then (1 : ℝ) else 0) +
          (∑ p ∈ A, if σ p ∉ A then (1 : ℝ) else 0) = (a : ℝ) := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ p ∈ A, ((if σ p ∈ A then (1 : ℝ) else 0) + (if σ p ∉ A then (1 : ℝ) else 0))
              = ∑ _p ∈ A, (1 : ℝ) := Finset.sum_congr rfl hsplit
          _ = (a : ℝ) := by simp [a]
      linarith
    rw [hexp, hprod_sum, hA_sum, hsum_σ]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, c]
    change (a : ℝ) - (∑ p ∈ A, if σ p ∉ A then (1 : ℝ) else 0) -
      (a : ℝ) / (N : ℝ) * (a : ℝ) - (a : ℝ) / (N : ℝ) * (a : ℝ) +
      (N : ℝ) * ((a : ℝ) / (N : ℝ) * ((a : ℝ) / (N : ℝ))) =
      (a : ℝ) * (b : ℝ) / (N : ℝ) - ∑ p ∈ A, if σ p ∉ A then (1 : ℝ) else 0
    field_simp
    nlinarith [habR]
  have hinner_eq : ∑ p : ZMod k × ZMod k, star (f p) * SimpleGraph.ggOp k f p =
      ((8 * ((a : ℝ) * (b : ℝ) / (N : ℝ)) - permCut : ℝ) : ℂ) := by
    have hterm : ∀ p : ZMod k × ZMod k, star (f p) * SimpleGraph.ggOp k f p =
        ((∑ i : Fin 8, fR p * fR (SimpleGraph.ggPerm k i p) : ℝ) : ℂ) := by
      intro p
      rw [SimpleGraph.ggOp_def]
      simp only [f, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum,
        Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [hterm, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [hinner_single, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_fin]
    have hcomm : (∑ i : Fin 8, ∑ p ∈ A, if SimpleGraph.ggPerm k i p ∉ A then (1 : ℝ) else 0) =
        permCut := Finset.sum_comm
    rw [hcomm]
    norm_num
  have hspec := SimpleGraph.ggOp_inner_abs_le (m := k) hsum_f
  rw [hinner_eq, hnorm_sq, Complex.norm_real, Real.norm_eq_abs] at hspec
  have hperm_ge : (1 / 25 : ℝ) * ((a : ℝ) * (b : ℝ) / (N : ℝ)) ≤ permCut := by
    have hle := le_of_abs_le hspec
    linarith
  have hperm_le_cut : permCut ≤ 8 * (simpleGraphCut (ggSimpleGraph k) A : ℝ) := by
    have hnat : (∑ p ∈ A, ∑ i : Fin 8, if SimpleGraph.ggPerm k i p ∉ A then (1 : ℕ) else 0) ≤
        8 * simpleGraphCut (ggSimpleGraph k) A := by
      rw [simpleGraphCut_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]
      have h1 : (∑ i : Fin 8, if SimpleGraph.ggPerm k i p ∉ A then (1 : ℕ) else 0) =
          ∑ q ∈ Finset.univ \ A,
            (Finset.univ.filter fun i : Fin 8 => SimpleGraph.ggPerm k i p = q).card := by
        rw [← Finset.sum_filter]
        have hfiber := Finset.card_eq_sum_card_fiberwise
          (f := fun i : Fin 8 => SimpleGraph.ggPerm k i p)
          (s := Finset.univ.filter fun i : Fin 8 => SimpleGraph.ggPerm k i p ∉ A)
          (t := Finset.univ \ A)
          (fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        rw [Finset.sum_const, smul_eq_mul, mul_one, hfiber]
        refine Finset.sum_congr rfl fun q hq => ?_
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hqNot : q ∉ A := (Finset.mem_sdiff.mp hq).2
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hqNot, h⟩⟩
      rw [h1]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqNot : q ∉ A := (Finset.mem_sdiff.mp hq).2
      have hne : p ≠ q := fun heq => hqNot (heq ▸ hp)
      by_cases hadj : (ggSimpleGraph k).Adj p q
      · simp only [hadj, ite_true, mul_one]
        exact (Finset.card_filter_le _ _).trans (by simp)
      · simp only [hadj, ite_false, mul_zero, Nat.le_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hadj ⟨hne, i, hi⟩
    have hcast : permCut =
        ((∑ p ∈ A, ∑ i : Fin 8, if SimpleGraph.ggPerm k i p ∉ A then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      simp only [permCut, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hcast]
    exact_mod_cast hnat
  have hmin_le : ((min a b : ℕ) : ℝ) / 2 ≤ (a : ℝ) * (b : ℝ) / (N : ℝ) := by
    have hmax : (N : ℝ) ≤ 2 * ((max a b : ℕ) : ℝ) := by
      have hnat : N ≤ 2 * max a b := by omega
      exact_mod_cast hnat
    have hprod : ((min a b : ℕ) : ℝ) * ((max a b : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by
      exact_mod_cast min_mul_max a b
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (min a b)]
  have hcast_min : min (a : ℝ) (b : ℝ) = ((min a b : ℕ) : ℝ) :=
    (Nat.cast_min (α := ℝ) a b).symm
  change (1 / 400 : ℝ) * min (a : ℝ) (b : ℝ) ≤ (simpleGraphCut (ggSimpleGraph k) A : ℝ)
  rw [hcast_min]
  linarith

end GabberGalilCore

section GeneralN

/-- Large-`n` (`n ≥ 10`) degree-`≤ 9` expander on `Fin n`: Gabber–Galil core on `k^2` vertices
(`k = ⌊√n⌋ ≥ 3`) plus `n - k^2 < k^2` degree-`1` leaves attached one-to-one to core vertices. -/
@[expose] def largeExpanderGraph (n : ℕ) (hn : 9 < n) : SimpleGraph (Fin n) :=
  let k := Nat.sqrt n
  have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  { Adj u v :=
      (∃ (hu : u.1 < k * k) (hv : v.1 < k * k),
        (ggSimpleGraph k).Adj (coreEquiv k ⟨u.1, hu⟩) (coreEquiv k ⟨v.1, hv⟩)) ∨
      (u.1 < k * k ∧ k * k ≤ v.1 ∧ v.1 - k * k = u.1) ∨
      (v.1 < k * k ∧ k * k ≤ u.1 ∧ u.1 - k * k = v.1)
    symm := ⟨by
      intro u v h
      rcases h with ⟨hu, hv, hadj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨hv, hu, (ggSimpleGraph k).symm.symm _ _ hadj⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
    loopless := ⟨by
      intro u h
      rcases h with ⟨hu, _, hadj⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact (ggSimpleGraph k).loopless.irrefl _ hadj
      · omega
      · omega⟩ }

instance instDecidableRelLargeExpanderGraph (n : ℕ) (hn : 9 < n) :
    DecidableRel (largeExpanderGraph n hn).Adj := by
  intro u v
  unfold largeExpanderGraph
  dsimp only
  set k := Nat.sqrt n
  have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  infer_instance

/-- Explicit degree-`≤ 9` expander on `Fin n` for every `n : ℕ`.
* For `n ≤ 9`, the complete graph `⊤` (degree `n - 1 ≤ 8`).
* For `n ≥ 10`, `largeExpanderGraph n`.
(`main.tex:161-164`) -/
@[expose] def expanderGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if hn : n ≤ 9 then ⊤ else largeExpanderGraph n (by omega)

instance instDecidableRelExpanderGraph (n : ℕ) : DecidableRel (expanderGraph n).Adj := by
  intro u v
  unfold expanderGraph
  split_ifs with hn
  · exact inferInstanceAs (Decidable (u ≠ v))
  · exact instDecidableRelLargeExpanderGraph n (by omega) u v

private theorem degree_eq_of_graph_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by
  subst h
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private theorem simpleGraphCut_eq_of_graph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂)
    (S : Finset V) : simpleGraphCut G₁ S = simpleGraphCut G₂ S := by
  subst h
  rw [simpleGraphCut_eq_sum, simpleGraphCut_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> rfl

/-- Every vertex in `expanderGraph n` has degree at most `9`. (`main.tex:163`) -/
theorem expanderGraph_degree_le (n : ℕ) (v : Fin n) :
    (expanderGraph n).degree v ≤ 9 := by
  by_cases hn : n ≤ 9
  · have hEq : expanderGraph n = (⊤ : SimpleGraph (Fin n)) := by
      simp [expanderGraph, hn]
    rw [degree_eq_of_graph_eq hEq v]
    calc
      (⊤ : SimpleGraph (Fin n)).degree v ≤ Fintype.card (Fin n) :=
        (SimpleGraph.degree_lt_card_verts (G := (⊤ : SimpleGraph (Fin n))) (v := v)).le
      _ = n := Fintype.card_fin n
      _ ≤ 9 := hn
  · have hgt : 9 < n := by omega
    have hEq : expanderGraph n = largeExpanderGraph n hgt := by
      simp [expanderGraph, hn]
    rw [degree_eq_of_graph_eq hEq v]
    let k := Nat.sqrt n
    have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
    have hk2_le : k * k ≤ n := Nat.sqrt_le n
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    rw [← (largeExpanderGraph n hgt).card_neighborFinset_eq_degree]
    by_cases hv : v.1 < k * k
    · let coreNbrs : Finset (Fin n) :=
        ((ggSimpleGraph k).neighborFinset (coreEquiv k ⟨v.1, hv⟩)).image
          (fun q => ⟨((coreEquiv k).symm q).1, lt_of_lt_of_le ((coreEquiv k).symm q).2 hk2_le⟩)
      let leafNbrs : Finset (Fin n) :=
        if hleaf : k * k + v.1 < n then {⟨k * k + v.1, hleaf⟩} else ∅
      have hsub : (largeExpanderGraph n hgt).neighborFinset v ⊆ coreNbrs ∪ leafNbrs := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        dsimp only [largeExpanderGraph] at hw
        rcases hw with ⟨_, hw_lt, hadj⟩ | ⟨_, hw_ge, hdiff⟩ | ⟨_, hv_ge, _⟩
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨coreEquiv k ⟨w.1, hw_lt⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, ?_⟩)
          ext
          simp
        · have hleaf : k * k + v.1 < n := by dsimp only [k]; omega
          refine Finset.mem_union_right _ ?_
          simp only [leafNbrs, dite_eq_left hleaf, Finset.mem_singleton]
          ext
          dsimp [k]
          omega
        · dsimp only [k] at hv; omega
      have hcore_card : coreNbrs.card ≤ 8 := by
        calc
          coreNbrs.card ≤ ((ggSimpleGraph k).neighborFinset (coreEquiv k ⟨v.1, hv⟩)).card :=
            Finset.card_image_le
          _ = (ggSimpleGraph k).degree (coreEquiv k ⟨v.1, hv⟩) :=
            SimpleGraph.card_neighborFinset_eq_degree _ _
          _ ≤ 8 := ggSimpleGraph_degree_le k _
      have hleaf_card : leafNbrs.card ≤ 1 := by
        dsimp only [leafNbrs]
        split_ifs <;> simp
      calc
        ((largeExpanderGraph n hgt).neighborFinset v).card ≤ (coreNbrs ∪ leafNbrs).card :=
          Finset.card_le_card hsub
        _ ≤ coreNbrs.card + leafNbrs.card := Finset.card_union_le _ _
        _ ≤ 8 + 1 := add_le_add hcore_card hleaf_card
        _ = 9 := rfl
    · have hanc : v.1 - k * k < n := by omega
      have hsub : (largeExpanderGraph n hgt).neighborFinset v ⊆ {⟨v.1 - k * k, hanc⟩} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        dsimp only [largeExpanderGraph] at hw
        rcases hw with ⟨hv_lt, _, _⟩ | ⟨hv_lt, _, _⟩ | ⟨_, _, hdiff⟩
        · exact absurd hv_lt hv
        · exact absurd hv_lt hv
        · simp only [Finset.mem_singleton]
          ext
          dsimp [k]
          omega
      calc
        ((largeExpanderGraph n hgt).neighborFinset v).card
            ≤ ({⟨v.1 - k * k, hanc⟩} : Finset (Fin n)).card :=
          Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ 9 := by omega

/-- `expanderGraph n` is an `expanderAlpha`-expander for every `n : ℕ`. (`main.tex:161-164`) -/
theorem isExpander_expanderGraph (n : ℕ) :
    IsExpander (expanderGraph n) expanderAlpha := by
  rw [isExpander_iff]
  intro S
  by_cases hn : n ≤ 9
  · have hEq : expanderGraph n = (⊤ : SimpleGraph (Fin n)) := by
      simp [expanderGraph, hn]
    rw [simpleGraphCut_eq_of_graph_eq hEq S]
    have hcut : simpleGraphCut (⊤ : SimpleGraph (Fin n)) S = S.card * (Finset.univ \ S).card := by
      rw [simpleGraphCut_eq_sum]
      calc
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (if (⊤ : SimpleGraph (Fin n)).Adj u v then 1 else 0)
            = ∑ u ∈ S, ∑ _v ∈ Finset.univ \ S, (1 : ℕ) := by
              refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
              have hne : u ≠ v := fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ hu)
              simp [hne]
        _ = S.card * (Finset.univ \ S).card := by simp
    rw [hcut]
    have hcast_min : min (S.card : ℝ) ((Finset.univ \ S).card : ℝ) =
        ((min S.card (Finset.univ \ S).card : ℕ) : ℝ) :=
      (Nat.cast_min (α := ℝ) S.card (Finset.univ \ S).card).symm
    rw [hcast_min]
    by_cases h0 : min S.card (Finset.univ \ S).card = 0
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    · have h1 : 1 ≤ max S.card (Finset.univ \ S).card := by omega
      have hle : min S.card (Finset.univ \ S).card ≤ S.card * (Finset.univ \ S).card := by
        rw [← min_mul_max]
        exact Nat.le_mul_of_pos_right _ h1
      have hleR : ((min S.card (Finset.univ \ S).card : ℕ) : ℝ) ≤
          ((S.card * (Finset.univ \ S).card : ℕ) : ℝ) := by exact_mod_cast hle
      have hα : expanderAlpha ≤ 1 := by norm_num [expanderAlpha]
      nlinarith [Nat.cast_nonneg (α := ℝ) (min S.card (Finset.univ \ S).card)]
  · have hgt : 9 < n := by omega
    have hEq : expanderGraph n = largeExpanderGraph n hgt := by
      simp [expanderGraph, hn]
    rw [simpleGraphCut_eq_of_graph_eq hEq S]
    let k := Nat.sqrt n
    have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
    have hk3 : 3 ≤ k := Nat.le_sqrt.mpr (by omega)
    have hk2_le : k * k ≤ n := Nat.sqrt_le n
    have hn_lt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hleaf_lt : n - k * k < k * k := by
      have : n < k * k + k * k := by nlinarith
      omega
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    set G := largeExpanderGraph n hgt
    set T : Finset (Fin n) := Finset.univ \ S
    set S₀ : Finset (Fin n) := S.filter fun u => u.1 < k * k
    set S₁ : Finset (Fin n) := S.filter fun u => k * k ≤ u.1
    set T₀ : Finset (Fin n) := T.filter fun u => u.1 < k * k
    set T₁ : Finset (Fin n) := T.filter fun u => k * k ≤ u.1
    have hS_union : S = S₀ ∪ S₁ := by
      ext u
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      by_cases hu : u.1 < k * k
      · have hnot : ¬ k * k ≤ u.1 := by omega
        simp [hu, hnot]
      · have hge : k * k ≤ u.1 := by omega
        simp [hu, hge]
    have hS_disj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hT_union : T = T₀ ∪ T₁ := by
      ext u
      simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter]
      by_cases hu : u.1 < k * k
      · have hnot : ¬ k * k ≤ u.1 := by omega
        simp [hu, hnot]
      · have hge : k * k ≤ u.1 := by omega
        simp [hu, hge]
    have hT_disj : Disjoint T₀ T₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hS_card : S.card = S₀.card + S₁.card := by
      rw [hS_union, Finset.card_union_of_disjoint hS_disj]
    have hT_card : T.card = T₀.card + T₁.card := by
      rw [hT_union, Finset.card_union_of_disjoint hT_disj]
    let coreEmb : Fin (k * k) ↪ Fin n :=
      ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hk2_le⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    set A : Finset (ZMod k × ZMod k) :=
      Finset.univ.filter fun q => coreEmb ((coreEquiv k).symm q) ∈ S
    have hA_card : A.card = S₀.card := by
      refine Finset.card_bij (fun q _ => coreEmb ((coreEquiv k).symm q)) ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, ((coreEquiv k).symm q).2⟩
      · intro q₁ _ q₂ _ h
        exact (coreEquiv k).symm.injective (coreEmb.injective h)
      · intro u hu
        obtain ⟨huS, hult⟩ := Finset.mem_filter.mp hu
        refine ⟨coreEquiv k ⟨u.1, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.symm_apply_apply]
          have hc : coreEmb ⟨u.1, hult⟩ = u := Fin.ext rfl
          rw [hc]
          exact huS
        · rw [Equiv.symm_apply_apply]
          exact Fin.ext rfl
    have hAc_card : (Finset.univ \ A).card = T₀.card := by
      refine Finset.card_bij (fun q _ => coreEmb ((coreEquiv k).symm q)) ?_ ?_ ?_
      · intro q hq
        have hnot : coreEmb ((coreEquiv k).symm q) ∉ S := by
          intro hm
          exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, ((coreEquiv k).symm q).2⟩
      · intro q₁ _ q₂ _ h
        exact (coreEquiv k).symm.injective (coreEmb.injective h)
      · intro u hu
        obtain ⟨huT, hult⟩ := Finset.mem_filter.mp hu
        have huNot : u ∉ S := (Finset.mem_sdiff.mp huT).2
        refine ⟨coreEquiv k ⟨u.1, hult⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hm
          apply huNot
          have hmem := (Finset.mem_filter.mp hm).2
          rw [Equiv.symm_apply_apply] at hmem
          exact (show coreEmb ⟨u.1, hult⟩ = u from Fin.ext rfl) ▸ hmem
        · rw [Equiv.symm_apply_apply]
          exact Fin.ext rfl
    let anchor : Fin n → Fin n := fun v => ⟨v.1 - k * k, by omega⟩
    set b₁ : ℕ := (S₁.filter fun v => anchor v ∈ T₀).card
    set b₂ : ℕ := (T₁.filter fun v => anchor v ∈ S₀).card
    have hS₁_le : S₁.card ≤ S₀.card + b₁ := by
      have hpart : S₁.card = b₁ + (S₁.filter fun v => ¬ anchor v ∈ T₀).card := by
        have hdisj : Disjoint (S₁.filter fun v => anchor v ∈ T₀)
            (S₁.filter fun v => ¬ anchor v ∈ T₀) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : S₁ = (S₁.filter fun v => anchor v ∈ T₀) ∪
            (S₁.filter fun v => ¬ anchor v ∈ T₀) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        calc
          S₁.card = ((S₁.filter fun v => anchor v ∈ T₀) ∪
              (S₁.filter fun v => ¬ anchor v ∈ T₀)).card := congrArg Finset.card hunion
          _ = b₁ + (S₁.filter fun v => ¬ anchor v ∈ T₀).card := Finset.card_union_of_disjoint hdisj
      have hrem : (S₁.filter fun v => ¬ anchor v ∈ T₀).card ≤ S₀.card := by
        refine Finset.card_le_card_of_injOn anchor ?_ ?_
        · intro v hv
          obtain ⟨hvS₁, hnotT₀⟩ := Finset.mem_filter.mp hv
          obtain ⟨_, hvge⟩ := Finset.mem_filter.mp hvS₁
          have halt : (anchor v).1 < k * k := by dsimp [anchor]; omega
          refine Finset.mem_filter.mpr ⟨?_, halt⟩
          by_contra hnotS
          exact hnotT₀ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩, halt⟩)
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 : k * k ≤ v₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
          have h2 : k * k ≤ v₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
          have hval : v₁.1 - k * k = v₂.1 - k * k := congrArg Fin.val heq
          exact Fin.ext (by omega)
      omega
    have hT₁_le : T₁.card ≤ T₀.card + b₂ := by
      have hpart : T₁.card = b₂ + (T₁.filter fun v => ¬ anchor v ∈ S₀).card := by
        have hdisj : Disjoint (T₁.filter fun v => anchor v ∈ S₀)
            (T₁.filter fun v => ¬ anchor v ∈ S₀) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : T₁ = (T₁.filter fun v => anchor v ∈ S₀) ∪
            (T₁.filter fun v => ¬ anchor v ∈ S₀) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        calc
          T₁.card = ((T₁.filter fun v => anchor v ∈ S₀) ∪
              (T₁.filter fun v => ¬ anchor v ∈ S₀)).card := congrArg Finset.card hunion
          _ = b₂ + (T₁.filter fun v => ¬ anchor v ∈ S₀).card := Finset.card_union_of_disjoint hdisj
      have hrem : (T₁.filter fun v => ¬ anchor v ∈ S₀).card ≤ T₀.card := by
        refine Finset.card_le_card_of_injOn anchor ?_ ?_
        · intro v hv
          obtain ⟨hvT₁, hnotS₀⟩ := Finset.mem_filter.mp hv
          obtain ⟨_, hvge⟩ := Finset.mem_filter.mp hvT₁
          have halt : (anchor v).1 < k * k := by dsimp [anchor]; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, halt⟩
          intro hS_in
          exact hnotS₀ (Finset.mem_filter.mpr ⟨hS_in, halt⟩)
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 : k * k ≤ v₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
          have h2 : k * k ≤ v₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
          have hval : v₁.1 - k * k = v₂.1 - k * k := congrArg Fin.val heq
          exact Fin.ext (by omega)
      omega
    have hcut_split : simpleGraphCut G S =
        (∑ u ∈ S₀, ∑ v ∈ T₀, if G.Adj u v then 1 else 0) +
        (∑ u ∈ S₀, ∑ v ∈ T₁, if G.Adj u v then 1 else 0) +
        (∑ u ∈ S₁, ∑ v ∈ T₀, if G.Adj u v then 1 else 0) +
        (∑ u ∈ S₁, ∑ v ∈ T₁, if G.Adj u v then 1 else 0) := by
      rw [simpleGraphCut_eq_sum]
      change ∑ u ∈ S, ∑ v ∈ T, (if G.Adj u v then 1 else 0) = _
      rw [hS_union, Finset.sum_union hS_disj]
      simp_rw [hT_union, Finset.sum_union hT_disj, Finset.sum_add_distrib]
      omega
    have hblock00 : (∑ u ∈ S₀, ∑ v ∈ T₀, if G.Adj u v then 1 else 0) =
        simpleGraphCut (ggSimpleGraph k) A := by
      rw [simpleGraphCut_eq_sum]
      refine Finset.sum_bij (fun u hu => coreEquiv k ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
        ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨huS, hult⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.symm_apply_apply]
        have hcore : coreEmb ⟨u.1, hult⟩ = u := Fin.ext rfl
        rwa [hcore]
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := (coreEquiv k).injective h
        exact Fin.ext (congrArg (fun x : Fin (k * k) => x.1) h1)
      · intro q hq
        refine ⟨coreEmb ((coreEquiv k).symm q),
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, ((coreEquiv k).symm q).2⟩, ?_⟩
        have hmk : (⟨(coreEmb ((coreEquiv k).symm q)).1, ((coreEquiv k).symm q).2⟩ :
            Fin (k * k)) = (coreEquiv k).symm q := Fin.ext rfl
        rw [hmk, Equiv.apply_symm_apply]
      · intro u hu
        have hult := (Finset.mem_filter.mp hu).2
        refine Finset.sum_bij (fun v hv => coreEquiv k ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
          ?_ ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvT, hvlt⟩ := Finset.mem_filter.mp hv
          have hvNot := (Finset.mem_sdiff.mp hvT).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hvNot ?_⟩
          have hmem := (Finset.mem_filter.mp hm).2
          rw [Equiv.symm_apply_apply] at hmem
          have hcore : coreEmb ⟨v.1, hvlt⟩ = v := Fin.ext rfl
          rwa [hcore] at hmem
        · intro v₁ hv₁ v₂ hv₂ h
          exact Fin.ext (congrArg (fun x : Fin (k * k) => x.1) ((coreEquiv k).injective h))
        · intro q hq
          have hnot : coreEmb ((coreEquiv k).symm q) ∉ S := fun hm =>
            (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          refine ⟨coreEmb ((coreEquiv k).symm q),
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩,
              ((coreEquiv k).symm q).2⟩, ?_⟩
          have hmk : (⟨(coreEmb ((coreEquiv k).symm q)).1, ((coreEquiv k).symm q).2⟩ :
              Fin (k * k)) = (coreEquiv k).symm q := Fin.ext rfl
          rw [hmk, Equiv.apply_symm_apply]
        · intro v hv
          have hvlt := (Finset.mem_filter.mp hv).2
          have hiff : G.Adj u v ↔
              (ggSimpleGraph k).Adj (coreEquiv k ⟨u.1, hult⟩) (coreEquiv k ⟨v.1, hvlt⟩) := by
            dsimp only [G, largeExpanderGraph]
            constructor
            · rintro (⟨_, _, hadj⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩)
              · exact hadj
              · dsimp only [k] at hvlt; omega
              · dsimp only [k] at hult; omega
            · intro hadj
              exact Or.inl ⟨hult, hvlt, hadj⟩
          simp [hiff]
    have hblock01 : (∑ u ∈ S₀, ∑ v ∈ T₁, if G.Adj u v then 1 else 0) = b₂ := by
      rw [Finset.sum_comm]
      have hterm : ∀ v ∈ T₁, (∑ u ∈ S₀, if G.Adj u v then 1 else 0) =
          if anchor v ∈ S₀ then 1 else 0 := by
        intro v hv
        have hvge := (Finset.mem_filter.mp hv).2
        have hiff : ∀ u ∈ S₀, G.Adj u v ↔ u = anchor v := by
          intro u hu
          have hult := (Finset.mem_filter.mp hu).2
          dsimp only [G, largeExpanderGraph]
          constructor
          · rintro (⟨_, hvlt, _⟩ | ⟨_, _, hdiff⟩ | ⟨hvlt, _, _⟩)
            · dsimp only [k] at hvge; omega
            · exact Fin.ext hdiff.symm
            · dsimp only [k] at hvge; omega
          · rintro rfl
            exact Or.inr (Or.inl ⟨hult, hvge, rfl⟩)
        calc
          ∑ u ∈ S₀, (if G.Adj u v then 1 else 0)
              = ∑ u ∈ S₀, (if u = anchor v then 1 else 0) :=
            Finset.sum_congr rfl fun u hu => by simp [hiff u hu]
          _ = if anchor v ∈ S₀ then 1 else 0 := by simp
      rw [Finset.sum_congr rfl hterm]
      simp [b₂]
    have hblock10 : (∑ u ∈ S₁, ∑ v ∈ T₀, if G.Adj u v then 1 else 0) = b₁ := by
      have hterm : ∀ u ∈ S₁, (∑ v ∈ T₀, if G.Adj u v then 1 else 0) =
          if anchor u ∈ T₀ then 1 else 0 := by
        intro u hu
        have huge := (Finset.mem_filter.mp hu).2
        have hiff : ∀ v ∈ T₀, G.Adj u v ↔ v = anchor u := by
          intro v hv
          have hvlt := (Finset.mem_filter.mp hv).2
          dsimp only [G, largeExpanderGraph]
          constructor
          · rintro (⟨hult, _, _⟩ | ⟨hult, _, _⟩ | ⟨_, _, hdiff⟩)
            · dsimp only [k] at huge; omega
            · dsimp only [k] at huge; omega
            · exact Fin.ext hdiff.symm
          · rintro rfl
            exact Or.inr (Or.inr ⟨hvlt, huge, rfl⟩)
        calc
          ∑ v ∈ T₀, (if G.Adj u v then 1 else 0)
              = ∑ v ∈ T₀, (if v = anchor u then 1 else 0) :=
            Finset.sum_congr rfl fun v hv => by simp [hiff v hv]
          _ = if anchor u ∈ T₀ then 1 else 0 := by simp
      rw [Finset.sum_congr rfl hterm]
      simp [b₁]
    have hcut_ge : simpleGraphCut (ggSimpleGraph k) A + b₁ + b₂ ≤ simpleGraphCut G S := by
      rw [hcut_split, hblock00, hblock01, hblock10]
      omega
    have hcore_exp := isExpander_iff.mp (isExpander_ggSimpleGraph k) A
    rw [hA_card, hAc_card] at hcore_exp
    have hmin_bound : min S.card T.card ≤ 2 * min S₀.card T₀.card + (b₁ + b₂) := by
      by_cases hle : S₀.card ≤ T₀.card
      · rw [min_eq_left hle]
        exact (min_le_left _ _).trans (by omega)
      · rw [min_eq_right (le_of_not_ge hle)]
        exact (min_le_right _ _).trans (by omega)
    have hminR : ((min S.card T.card : ℕ) : ℝ) ≤
        2 * ((min S₀.card T₀.card : ℕ) : ℝ) + ((b₁ + b₂ : ℕ) : ℝ) := by
      exact_mod_cast hmin_bound
    have hcutR : (simpleGraphCut (ggSimpleGraph k) A : ℝ) + ((b₁ + b₂ : ℕ) : ℝ) ≤
        (simpleGraphCut G S : ℝ) := by
      have : simpleGraphCut (ggSimpleGraph k) A + (b₁ + b₂) ≤ simpleGraphCut G S := by omega
      exact_mod_cast this
    have hα : expanderAlpha = 1 / 800 := rfl
    have hcm1 : min (S.card : ℝ) (T.card : ℝ) = ((min S.card T.card : ℕ) : ℝ) :=
      (Nat.cast_min (α := ℝ) S.card T.card).symm
    have hcm2 : min (S₀.card : ℝ) (T₀.card : ℝ) = ((min S₀.card T₀.card : ℕ) : ℝ) :=
      (Nat.cast_min (α := ℝ) S₀.card T₀.card).symm
    rw [hα, hcm1]
    rw [hcm2] at hcore_exp
    linarith [Nat.cast_nonneg (α := ℝ) (b₁ + b₂)]

/-- Number of directed pairs `(u, v)` that are adjacent in `expanderGraph n` is at most `9 * n`.
(`main.tex:163, 199`) -/
theorem expanderGraph_directedEdgeCount_le (n : ℕ) :
    edgeCount (fun u v : Fin n => if (expanderGraph n).Adj u v then (1 : ℝ) else 0) ≤ 9 * n := by
  have hcard : edgeCount (fun u v : Fin n => if (expanderGraph n).Adj u v then (1 : ℝ) else 0) =
      ∑ u : Fin n, (expanderGraph n).degree u := by
    rw [edgeCount_eq_card_filter]
    have h1 : ∀ u : Fin n,
        ((Finset.univ.filter fun e : Fin n × Fin n =>
          (if (expanderGraph n).Adj e.1 e.2 then (1 : ℝ) else 0) ≠ 0).filter
          fun e => e.1 = u).card = (expanderGraph n).degree u := by
      intro u
      rw [← (expanderGraph n).card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
        have hne := (Finset.mem_filter.mp he1).2
        have hadj : (expanderGraph n).Adj e.1 e.2 := by
          by_contra h
          simp [h] at hne
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (he2 ▸ hadj)
      · intro e₁ he₁ e₂ he₂ h
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        exact Prod.ext (h1.trans h2.symm) h
      · intro v hv
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
        refine ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, rfl⟩
        simp [hadj]
    have htot : (Finset.univ.filter fun e : Fin n × Fin n =>
        (if (expanderGraph n).Adj e.1 e.2 then (1 : ℝ) else 0) ≠ 0).card =
        ∑ u : Fin n, ((Finset.univ.filter fun e : Fin n × Fin n =>
          (if (expanderGraph n).Adj e.1 e.2 then (1 : ℝ) else 0) ≠ 0).filter
          fun e => e.1 = u).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [htot]
    exact Finset.sum_congr rfl fun u _ => h1 u
  rw [hcard]
  calc
    ∑ u : Fin n, (expanderGraph n).degree u ≤ ∑ _u : Fin n, 9 :=
      Finset.sum_le_sum fun u _ => expanderGraph_degree_le n u
    _ = 9 * n := by simp [Nat.mul_comm]

/-- **Lemma `lem:expander` (Theorem 2.4 of [Chuzhoy2019], `main.tex:161-164`)**: there exists a
universal constant `α₀ > 0` such that for every `n : ℕ`, `expanderGraph n` is an `α₀`-expander on
`n` vertices in which every vertex has degree at most `9` (and hence `O(n)` edges). -/
theorem lemma_expander :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ n : ℕ,
      IsExpander (expanderGraph n) α₀ ∧ (∀ v : Fin n, (expanderGraph n).degree v ≤ 9) :=
  ⟨expanderAlpha, expanderAlpha_pos, fun n =>
    ⟨isExpander_expanderGraph n, expanderGraph_degree_le n⟩⟩

end GeneralN

end Papers.arxiv_2104_07898
