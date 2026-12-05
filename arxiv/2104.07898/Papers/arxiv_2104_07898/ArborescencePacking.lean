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

public import CslibFrontier.Algorithms.Lean.Arborescence.ChuLiuEdmonds
public import Papers.arxiv_2104_07898.ArborescenceDuality

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.FinEnum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finding a 1-Respecting Arborescence via MWU Packing (Section 4, Lemma `thm:tree-packing`)

This module completes Section 4 (`main.tex:209-212, 263-279`) of Cen, Li, Nanongkai, Panigrahi,
and Saranurak (`arXiv:2104.07898`), unconditionally under standard Lean axioms. Combining cut
sparsification (`Sparsification.lean`), Young's packing lemma (`ArborescenceDuality.lean`),
Edmonds–Gabow duality (`ArborescenceDuality.lean`), and a min-cost `s`-arborescence oracle
(canonically instantiated via `Cslib.Algorithms.Lean.Arborescence.edmondsOut`), we prove Lemma
`thm:tree-packing`.

## Main definitions

* `Papers.arxiv_2104_07898.IsMinArbOracle`, `edmondsMinArbOracle`: min-cost spanning
  `s`-arborescence oracle specification and constructive Chu–Liu/Edmonds realization.
* `Papers.arxiv_2104_07898.treePackingRounds`, `mwuArbWeights`, `mwuArbIterate`,
  `treePackingPMF`: Section 4 randomized arborescence-sampling algorithm (`main.tex:263-279`).

## Main results

* `Papers.arxiv_2104_07898.edmondsMinArbOracle_spec`: unconditional correctness of the
  Chu–Liu/Edmonds oracle instantiation.
* `Papers.arxiv_2104_07898.mwuArbIterate_half_oneRespects`: deterministic MWU guarantee that at
  least half of the `T = O(√n log n)` iterates 1-respect an unbalanced mincut on a good sparsifier.
* `Papers.arxiv_2104_07898.lemma_tree_packing`: Lemma `thm:tree-packing` (`main.tex:209-212`).
-/

public section

namespace Papers.arxiv_2104_07898

open Cslib.WeightedCut
open Cslib.Probability.PMF

section TreePacking

/-- Specification of a minimum-cost spanning `s`-arborescence oracle over arbitrary root
`s : Fin n` on the positive-weight arcs of `H : Fin n → Fin n → ℝ` with arc costs
`c : Fin n → Fin n → ℝ`. (`main.tex:277-278`, citing [Gabow1986]) -/
def IsMinArbOracle (n : ℕ)
    (solver : (H : Fin n → Fin n → ℝ) → (c : Fin n → Fin n → ℝ) → (s : Fin n) →
      Option (SArb (Fin n) s)) : Prop :=
  ∀ (H c : Fin n → Fin n → ℝ) (s : Fin n),
    (∀ A : SArb (Fin n) s, solver H c s = some A →
      (∀ u v, A.hasArc u v → 0 < H u v) ∧
      ∀ B : SArb (Fin n) s, (∀ u v, B.hasArc u v → 0 < H u v) →
        (∑ v ∈ Finset.univ.erase s, c (A.parent v) v) ≤
          (∑ v ∈ Finset.univ.erase s, c (B.parent v) v)) ∧
    (solver H c s = none →
      ∀ B : SArb (Fin n) s, ¬ ∀ u v, B.hasArc u v → 0 < H u v)

/-- Canonical constructive realization of `IsMinArbOracle` via the verified Chu–Liu/Edmonds
algorithm `Cslib.Algorithms.Lean.Arborescence.edmondsOut`. -/
noncomputable def edmondsMinArbOracle (n : ℕ)
    (H c : Fin n → Fin n → ℝ) (s : Fin n) : Option (SArb (Fin n) s) := by
  classical
  let G : Digraph (Fin n) := ⟨fun u v => 0 < H u v⟩
  exact match h : Cslib.Algorithms.Lean.Arborescence.edmondsOut G c s with
    | none => none
    | some p =>
      let hspec :=
        (Cslib.Algorithms.Lean.Arborescence.edmondsOut_spec (G := G) (c := c) (r := s)).1 p h
      some ⟨p, hspec.1.root, hspec.1.reach⟩

/-- `edmondsMinArbOracle` satisfies `IsMinArbOracle` unconditionally. -/
theorem edmondsMinArbOracle_spec (n : ℕ) : IsMinArbOracle n (edmondsMinArbOracle n) := by
  classical
  intro H c s
  let G : Digraph (Fin n) := ⟨fun u v => 0 < H u v⟩
  have hspec := Cslib.Algorithms.Lean.Arborescence.edmondsOut_spec (G := G) (c := c) (r := s)
  unfold edmondsMinArbOracle
  dsimp only
  split
  · rename_i hnone
    refine ⟨fun A hA => (by cases hA), fun _ B hB => ?_⟩
    have hparent : Cslib.Algorithms.Lean.Arborescence.IsInArborescenceParent
        (fun u w => G.Adj w u) s B.parent :=
      ⟨B.parent_root, fun v hv => hB (B.parent v) v ⟨hv, rfl⟩, B.reaches_root⟩
    exact hspec.2 hnone B.parent hparent
  · rename_i p hsome
    refine ⟨fun A hA => ?_, fun h => (by cases h)⟩
    have hA_eq : A = ⟨p, (hspec.1 p hsome).1.root, (hspec.1 p hsome).1.reach⟩ := by
      simpa using hA.symm
    subst hA_eq
    refine ⟨fun u v ⟨hvs, hpv⟩ => ?_, fun B hB => ?_⟩
    · subst hpv
      exact (hspec.1 p hsome).1.adj v hvs
    · have hB_in : Cslib.Algorithms.Lean.Arborescence.IsInArborescenceParent
          (fun u w => G.Adj w u) s B.parent :=
        ⟨B.parent_root, fun v hv => hB (B.parent v) v ⟨hv, rfl⟩, B.reaches_root⟩
      have hmin := (hspec.1 p hsome).2 B.parent hB_in
      simp only [Cslib.Algorithms.Lean.Arborescence.parentCost] at hmin
      have hinst : @Finset.univ (Fin n) FinEnum.instFintype =
          @Finset.univ (Fin n) (Fin.fintype n) :=
        congrArg (@Finset.univ (Fin n)) (Subsingleton.elim _ _)
      simpa only [hinst] using hmin

/-- Number of MWU rounds `T(n) = max 1 ⌈510 √n log(10 n²)⌉₊ = O(√n log n)` used by
Lemma `thm:tree-packing` with `ε = 1 / 10`. (`main.tex:269`) -/
noncomputable def treePackingRounds (n : ℕ) : ℕ :=
  max 1 ⌈510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2)⌉₊

/-- Positive lower bound `1 ≤ treePackingRounds n`. -/
theorem one_le_treePackingRounds (n : ℕ) : 1 ≤ treePackingRounds n :=
  le_max_left _ _

/-- Asymptotic bound `treePackingRounds n ≤ 3062 √n log n` for all `n ≥ 2`. (`main.tex:269`) -/
theorem treePackingRounds_le {n : ℕ} (hn : 2 ≤ n) :
    (treePackingRounds n : ℝ) ≤ 3062 * Real.sqrt n * Real.log n := by
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n := hhalf_le_log2.trans hlog2_le
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog10_le : Real.log (10 * (n : ℝ) ^ 2) ≤ 6 * Real.log n := by
    have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog10 : Real.log 10 ≤ 4 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num) h10
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith
  have hx_nn : 0 ≤ 510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2) := by
    have h10n : (1 : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log (10 * (n : ℝ) ^ 2) := Real.log_nonneg h10n
    positivity
  have hceil : (⌈510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2)⌉₊ : ℝ) ≤
      510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2) + 1 :=
    (Nat.ceil_lt_add_one hx_nn).le
  have hprod_le : 510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2) ≤
      3060 * Real.sqrt n * Real.log n := by
    have := mul_le_mul_of_nonneg_left hlog10_le (show 0 ≤ 510 * Real.sqrt n by positivity)
    linarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt n * Real.log n := by nlinarith
  unfold treePackingRounds
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Active (positive-weight) directed edges of a real-weighted graph `H` on `Fin n`. -/
noncomputable def activeEdges {n : ℕ} (H : Fin n → Fin n → ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => 0 < H e.1 e.2

/-- Deterministic MWU arborescence packing sequence on a sparsified digraph `H`, calling `oracle`
exactly `T = treePackingRounds n` times (`ε = 1 / 10`, width `ω = 1`). (`main.tex:248-250, 269`) -/
noncomputable def mwuArbWeights {n : ℕ}
    (oracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) → Option (SArb (Fin n) s))
    (H : Fin n → Fin n → ℝ) (s : Fin n) : ℕ → (Fin n → Fin n → ℝ)
  | 0 => fun _ _ => 1
  | k + 1 =>
    let y := mwuArbWeights oracle H s k
    let c : Fin n → Fin n → ℝ := fun u v => y u v / H u v
    match oracle H c s with
    | none => y
    | some A =>
      fun u v => y u v * (1 + (1 / 10 : ℝ) * (if A.hasArc u v then 1 / H u v else 0))

/-- The `k`-th spanning `s`-arborescence produced by `mwuArbWeights` on `H` (falling back to
`SArb.star s` if `H` admits no spanning `s`-arborescence). -/
noncomputable def mwuArbIterate {n : ℕ}
    (oracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) → Option (SArb (Fin n) s))
    (H : Fin n → Fin n → ℝ) (s : Fin n) (k : ℕ) : SArb (Fin n) s :=
  let y := mwuArbWeights oracle H s k
  let c : Fin n → Fin n → ℝ := fun u v => y u v / H u v
  (oracle H c s).getD (SArb.star s)

/-- Deterministic MWU guarantee on a good sparsifier `H`: if `H` preserves the unbalanced mincut
`SStar` and all cuts to within `1 ± 1/10`, satisfies `H u v ≥ 1` on positive arcs, and has at most
`10 * n^2` edges, then at least half of the `T = treePackingRounds n` iterates `mwuArbIterate`
1-respect `SStar`. (`main.tex:265-275`) -/
theorem mwuArbIterate_half_oneRespects {n : ℕ} (hn : 2 ≤ n)
    {oracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) → Option (SArb (Fin n) s)}
    (horacle : IsMinArbOracle n oracle)
    (w : Fin n → Fin n → ℕ) (hlam_pos : 0 < minCut w)
    {s : Fin n} {SStar : Finset (Fin n)}
    (hSStar_min : IsGlobalMinCut w SStar) (hs : s ∈ SStar)
    (hSStar_unbal : (min SStar.card (Finset.univ \ SStar).card : ℝ) ≤
      sparsifyTheta (1 / 10) * Real.sqrt n / Real.log n)
    {p : ℝ} (hp0 : 0 < p) (hp_lam : p * ((minCut w : ℕ) : ℝ) ≤ 2 * Real.sqrt n)
    {H : Fin n → Fin n → ℝ}
    (hH_nn : ∀ u v, 0 ≤ H u v)
    (hH_ge_one : ∀ u v, H u v ≠ 0 → 1 ≤ H u v)
    (hH_edges : edgeCount H ≤ 10 * edgeCount w)
    (hH_good : IsGoodSparsifier w p (1 / 10) H)
    [DecidablePred fun k : Fin (treePackingRounds n) =>
      KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar] :
    let T := treePackingRounds n
    (T : ℝ) / 2 ≤
      (((Finset.univ : Finset (Fin T)).filter fun k : Fin T =>
        KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar).card : ℝ) := by
  classical
  set T : ℕ := treePackingRounds n
  have hT_pos : 1 ≤ T := one_le_treePackingRounds n
  have hT_Rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hcard_fin : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hlamR_pos : (0 : ℝ) < (minCut w : ℕ) := Nat.cast_pos.mpr hlam_pos
  have hSStar_cut : IsSCut s SStar :=
    isSCut_iff.mpr ⟨hs, hSStar_min.isNonTrivialCut.2⟩
  -- Bounds on `lamH = sMinCutReal H s`
  set lamH : ℝ := sMinCutReal H s
  have hlamH_lo : (9 / 10 : ℝ) * p * ((minCut w : ℕ) : ℝ) ≤ lamH := by
    obtain ⟨S, hS_cut, hS_eq⟩ := exists_sMinCutReal_achiever hcard_fin H s
    dsimp only [lamH]
    rw [← hS_eq]
    have h2 := hH_good.lower_bound hS_cut.isNonTrivialCut
    linarith only [h2]
  have hlamH_pos : 0 < lamH := by
    have : 0 < (9 / 10 : ℝ) * p * ((minCut w : ℕ) : ℝ) := by positivity
    linarith only [this, hlamH_lo]
  have hcutH_SStar_hi : cutWeight H SStar ≤ (11 / 10 : ℝ) * p * ((minCut w : ℕ) : ℝ) := by
    have h1 := (hH_good.small_cut hSStar_min.isNonTrivialCut hSStar_unbal).2
    rw [hSStar_min.cutWeight_eq] at h1
    linarith only [h1]
  have hlamH_hi : lamH ≤ (11 / 5 : ℝ) * Real.sqrt n := by
    have h1 : lamH ≤ cutWeight H SStar := sMinCutReal_le_cutWeight H hSStar_cut
    linarith only [h1, hcutH_SStar_hi, hp_lam]
  -- Gabow duality gives an optimal fractional packing `x₀` supported on `activeEdges H`
  obtain ⟨⟨x₀, hx₀_pack, hx₀_val⟩, _⟩ := lemma_gabow_duality hcard_fin H hH_nn s
  have hx₀_supp : ∀ A : SArb (Fin n) s, 0 < x₀ A → ∀ u v, A.hasArc u v → 0 < H u v := by
    intro A hA_pos u v harc
    have hle : x₀ A ≤ ∑ B : SArb (Fin n) s, if B.hasArc u v then x₀ B else 0 := by
      calc
        x₀ A = if A.hasArc u v then x₀ A else 0 := by simp [harc]
        _ ≤ ∑ B : SArb (Fin n) s, if B.hasArc u v then x₀ B else 0 :=
          Finset.single_le_sum (f := fun B : SArb (Fin n) s => if B.hasArc u v then x₀ B else 0)
            (fun B _ => by split_ifs <;> [exact hx₀_pack.nonneg B; exact le_rfl])
            (Finset.mem_univ A)
    have hcap := hx₀_pack.arc_load_le u v
    linarith only [hA_pos, hle, hcap]
  -- At least one spanning `s`-arborescence exists in `activeEdges H`
  have hexists_valid_arb : ∃ A : SArb (Fin n) s, ∀ u v, A.hasArc u v → 0 < H u v := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ A : SArb (Fin n) s, x₀ A = 0 := by
      intro A
      by_contra hne
      have hpos : 0 < x₀ A := lt_of_le_of_ne (hx₀_pack.nonneg A) (Ne.symm hne)
      obtain ⟨u, v, harc, hle0⟩ := hnone A
      exact not_lt.mpr hle0 (hx₀_supp A hpos u v harc)
    have hval0 : packingValue x₀ = 0 := by
      rw [packingValue_eq_sum]
      exact Finset.sum_eq_zero fun A _ => hall0 A
    linarith only [hlamH_pos, hx₀_val, hval0]
  -- Active edges `E = activeEdges H` has `1 ≤ |E| ≤ 10 * n^2`
  set E : Finset (Fin n × Fin n) := activeEdges H
  set mH : ℕ := E.card
  have hmH_pos : 1 ≤ mH := by
    obtain ⟨A, hA⟩ := hexists_valid_arb
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨v, hvs⟩ : ∃ v : Fin n, v ≠ s := by
      by_cases hs0 : s = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => h01 (hs0.symm.trans h.symm)⟩
      · exact ⟨⟨0, by omega⟩, fun h => hs0 h.symm⟩
    have hmem : (A.parent v, v) ∈ E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA (A.parent v) v ⟨hvs, rfl⟩⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hmH_le : mH ≤ 10 * n ^ 2 := by
    have hE_eq : mH = edgeCount H := by
      dsimp only [mH]
      rw [edgeCount_eq_card_filter]
      congr 1
      ext e
      simp only [E, activeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ne_of_gt h, fun h => lt_of_le_of_ne (hH_nn e.1 e.2) (Ne.symm h)⟩
    have hm_le : edgeCount w ≤ n ^ 2 := by
      rw [edgeCount_eq_card_filter]
      calc
        (Finset.univ.filter fun e : Fin n × Fin n => w e.1 e.2 ≠ 0).card
            ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    omega
  -- Instantiate Young's packing problem on `SArb (Fin n) s → ℝ` with `mH` active edges
  let eEquiv : Fin mH ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let ValidArb : Set (SArb (Fin n) s) := {A | ∀ u v, A.hasArc u v → 0 < H u v}
  let P : Set (SArb (Fin n) s → ℝ) :=
    {x | (∀ A, 0 ≤ x A) ∧ (∀ A, A ∉ ValidArb → x A = 0) ∧ ∑ A : SArb (Fin n) s, x A = 1}
  have hP_conv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun A => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 A)) (mul_nonneg hb (hy.1 A)),
      fun A hA => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.1 A hA, hy.2.1 A hA,
          mul_zero, add_zero],
      by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.2, hy.2.2, mul_one, hab]⟩
  let f : Fin mH → ((SArb (Fin n) s → ℝ) →ₗ[ℝ] ℝ) := fun j =>
    { toFun := fun x =>
        (∑ A : SArb (Fin n) s, if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A else 0) /
          H (eEquiv j).1.1 (eEquiv j).1.2
      map_add' := fun x y => by
        have h1 : (∑ A : SArb (Fin n) s,
            if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A + y A else 0) =
            (∑ A : SArb (Fin n) s,
              if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A else 0) +
            (∑ A : SArb (Fin n) s,
              if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then y A else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
        simp only [Pi.add_apply, h1, add_div]
      map_smul' := fun r x => by
        have h1 : (∑ A : SArb (Fin n) s,
            if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then r * x A else 0) =
            r * ∑ A : SArb (Fin n) s,
              if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h1, mul_div_assoc] }
  -- Helper: evaluate `∑ j, y j * f j x` for a single arborescence indicator `e_A`
  let indArb : SArb (Fin n) s → (SArb (Fin n) s → ℝ) :=
    fun A B => if B = A then 1 else 0
  let liftY : (Fin mH → ℝ) → (Fin n → Fin n → ℝ) := fun y u v =>
    if h : (u, v) ∈ E then y (eEquiv.symm ⟨(u, v), h⟩) else 1
  let packOracle : (Fin mH → ℝ) → (SArb (Fin n) s → ℝ) := fun y =>
    let c : Fin n → Fin n → ℝ := fun u v => liftY y u v / H u v
    indArb ((oracle H c s).getD (SArb.star s))
  -- Cost identity for any valid arborescence `A ∈ ValidArb`
  have hcost_valid : ∀ (y : Fin mH → ℝ) (A : SArb (Fin n) s), A ∈ ValidArb →
      ∑ j : Fin mH, y j * f j (indArb A) =
        ∑ v ∈ Finset.univ.erase s, liftY y (A.parent v) v / H (A.parent v) v := by
    intro y A hA
    have hterm : ∀ j : Fin mH,
        y j * f j (indArb A) =
          if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then
            y j / H (eEquiv j).1.1 (eEquiv j).1.2
          else 0 := by
      intro j
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk, indArb]
      have hsum : (∑ B : SArb (Fin n) s,
          if B.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then (if B = A then (1 : ℝ) else 0) else 0) =
          if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then 1 else 0 := by
        rw [Finset.sum_eq_single A]
        · simp
        · intro B _ hBA; simp [hBA]
        · intro h; exact absurd (Finset.mem_univ A) h
      rw [hsum]
      split_ifs <;> ring
    simp_rw [hterm]
    -- Reindex `j : Fin mH` to `e : E` and match with `v ∈ univ.erase s ↦ (A.parent v, v)`
    have hreindex : (∑ j : Fin mH,
        if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then
          y j / H (eEquiv j).1.1 (eEquiv j).1.2 else 0) =
        ∑ e : E, if A.hasArc e.1.1 e.1.2 then y (eEquiv.symm e) / H e.1.1 e.1.2 else 0 := by
      rw [← Equiv.sum_comp eEquiv]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hreindex]
    have hfilt : (∑ e : E,
        if A.hasArc e.1.1 e.1.2 then y (eEquiv.symm e) / H e.1.1 e.1.2 else 0) =
        ∑ e ∈ Finset.univ.filter (fun e : E => A.hasArc e.1.1 e.1.2),
          y (eEquiv.symm e) / H e.1.1 e.1.2 := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun e _ => e.1.2) ?_ ?_ ?_ ?_
    · intro e he
      have harc : A.hasArc e.1.1 e.1.2 := (Finset.mem_filter.mp he).2
      exact Finset.mem_erase.mpr ⟨harc.1, Finset.mem_univ _⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : A.hasArc e₁.1.1 e₁.1.2 := (Finset.mem_filter.mp he₁).2
      have h2 : A.hasArc e₂.1.1 e₂.1.2 := (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      apply Prod.ext
      · rw [← h1.2, ← h2.2, heq]
      · exact heq
    · intro v hv
      have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
      have hmemE : (A.parent v, v) ∈ E :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA (A.parent v) v ⟨hvs, rfl⟩⟩
      exact ⟨⟨(A.parent v, v), hmemE⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hvs, rfl⟩⟩, rfl⟩
    · intro e he
      have harc : A.hasArc e.1.1 e.1.2 := (Finset.mem_filter.mp he).2
      have hpv : A.parent e.1.2 = e.1.1 := harc.2
      rw [hpv]
      dsimp only [liftY]
      rw [dite_eq_left e.2]
  -- Prove `packOracle` is a valid `IsPackingOracle P f packOracle`
  have hpack_oracle : IsPackingOracle P f packOracle := by
    rw [isPackingOracle_iff]
    intro y _
    let c : Fin n → Fin n → ℝ := fun u v => liftY y u v / H u v
    obtain ⟨A₀, hA₀_some⟩ : ∃ A₀ : SArb (Fin n) s, oracle H c s = some A₀ := by
      cases h : oracle H c s with
      | none =>
        obtain ⟨B, hB⟩ := hexists_valid_arb
        exact absurd hB ((horacle H c s).2 h B)
      | some A₀ => exact ⟨A₀, rfl⟩
    obtain ⟨hA₀_valid, hA₀_min⟩ := (horacle H c s).1 A₀ hA₀_some
    have hpo_eq : packOracle y = indArb A₀ := by
      simp [packOracle, c, hA₀_some]
    rw [hpo_eq]
    have hind_mem : indArb A₀ ∈ P := by
      refine ⟨fun B => by dsimp [indArb]; split_ifs <;> norm_num,
        fun B hB => by
          dsimp [indArb]
          have hne : B ≠ A₀ := fun h => hB (h ▸ hA₀_valid)
          simp [hne],
        by simp [indArb]⟩
    refine ⟨hind_mem, fun x hx => ?_⟩
    have hlin : ∑ j : Fin mH, y j * f j x =
        ∑ B : SArb (Fin n) s, x B * (∑ j : Fin mH, y j * f j (indArb B)) := by
      have hdecomp : x = ∑ B : SArb (Fin n) s, x B • indArb B := by
        ext B; simp [indArb]
      conv_lhs => rw [hdecomp]
      simp_rw [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun j _ => by ring
    rw [hlin]
    have hle_each : ∀ B : SArb (Fin n) s,
        x B * (∑ j : Fin mH, y j * f j (indArb A₀)) ≤
          x B * (∑ j : Fin mH, y j * f j (indArb B)) := by
      intro B
      by_cases hBv : B ∈ ValidArb
      · refine mul_le_mul_of_nonneg_left ?_ (hx.1 B)
        rw [hcost_valid y A₀ hA₀_valid, hcost_valid y B hBv]
        exact hA₀_min B hBv
      · rw [hx.2.1 B hBv, zero_mul, zero_mul]
    calc
      ∑ j : Fin mH, y j * f j (indArb A₀)
          = (∑ B : SArb (Fin n) s, x B) * (∑ j : Fin mH, y j * f j (indArb A₀)) := by
        rw [hx.2.2, one_mul]
      _ = ∑ B : SArb (Fin n) s, x B * (∑ j : Fin mH, y j * f j (indArb A₀)) :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ B : SArb (Fin n) s, x B * (∑ j : Fin mH, y j * f j (indArb B)) :=
        Finset.sum_le_sum fun B _ => hle_each B
  -- Verify `mwuArbWeights` and `mwuArbIterate` match `youngWeights` and `youngIterate`
  have hmatch : ∀ k : ℕ,
      (∀ j : Fin mH,
        mwuArbWeights oracle H s k (eEquiv j).1.1 (eEquiv j).1.2 =
          youngWeights f packOracle (1 / 10) 1 k j) ∧
      (∀ u v, (u, v) ∉ E → mwuArbWeights oracle H s k u v = 1) ∧
      youngIterate f packOracle (1 / 10) 1 k = indArb (mwuArbIterate oracle H s k) ∧
      mwuArbIterate oracle H s k ∈ ValidArb := by
    intro k
    induction k with
    | zero =>
      have hlift : liftY (youngWeights f packOracle (1 / 10) 1 0) =
          mwuArbWeights oracle H s 0 := by
        ext u v
        dsimp only [liftY, mwuArbWeights]
        split_ifs
        · exact youngWeights_zero _ _ _ _ _
        · rfl
      have horc_eq : youngIterate f packOracle (1 / 10) 1 0 =
          indArb (mwuArbIterate oracle H s 0) := by
        rw [youngIterate_eq]
        dsimp only [packOracle, mwuArbIterate]
        rw [hlift]
      have hvalid0 : mwuArbIterate oracle H s 0 ∈ ValidArb := by
        dsimp only [mwuArbIterate]
        let c : Fin n → Fin n → ℝ := fun u v => mwuArbWeights oracle H s 0 u v / H u v
        cases h : oracle H c s with
        | none =>
          obtain ⟨B, hB⟩ := hexists_valid_arb
          exact absurd hB ((horacle H c s).2 h B)
        | some A₀ => exact ((horacle H c s).1 A₀ h).1
      exact ⟨fun j => (youngWeights_zero _ _ _ _ j).symm, fun _ _ _ => rfl, horc_eq, hvalid0⟩
    | succ k ih =>
      obtain ⟨hyeq, hout, hiter, hvalk⟩ := ih
      have hliftk : liftY (youngWeights f packOracle (1 / 10) 1 k) =
          mwuArbWeights oracle H s k := by
        ext u v
        by_cases hmem : (u, v) ∈ E
        · simp only [liftY, hmem, dite_true]
          have h1 := hyeq (eEquiv.symm ⟨(u, v), hmem⟩)
          simpa using h1.symm
        · simp only [liftY, hmem, dite_false]
          exact (hout u v hmem).symm
      let ck : Fin n → Fin n → ℝ := fun u v => mwuArbWeights oracle H s k u v / H u v
      obtain ⟨Ak, hAk_some⟩ : ∃ Ak : SArb (Fin n) s, oracle H ck s = some Ak := by
        cases h : oracle H ck s with
        | none =>
          obtain ⟨B, hB⟩ := hexists_valid_arb
          exact absurd hB ((horacle H ck s).2 h B)
        | some Ak => exact ⟨Ak, rfl⟩
      have hAk_eq : mwuArbIterate oracle H s k = Ak := by
        simp [mwuArbIterate, ck, hAk_some]
      have hAk_valid : Ak ∈ ValidArb := hAk_eq ▸ hvalk
      have hyeq_succ : ∀ j : Fin mH,
          mwuArbWeights oracle H s (k + 1) (eEquiv j).1.1 (eEquiv j).1.2 =
            youngWeights f packOracle (1 / 10) 1 (k + 1) j := by
        intro j
        have hstepL : mwuArbWeights oracle H s (k + 1) (eEquiv j).1.1 (eEquiv j).1.2 =
            mwuArbWeights oracle H s k (eEquiv j).1.1 (eEquiv j).1.2 *
              (1 + (1 / 10 : ℝ) *
                (if Ak.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then
                  1 / H (eEquiv j).1.1 (eEquiv j).1.2 else 0)) := by
          dsimp only [mwuArbWeights]
          change (match oracle H ck s with
            | none => mwuArbWeights oracle H s k
            | some A => fun u v => mwuArbWeights oracle H s k u v *
                (1 + (1 / 10 : ℝ) * (if A.hasArc u v then 1 / H u v else 0)))
            (eEquiv j).1.1 (eEquiv j).1.2 = _
          rw [hAk_some]
        have hfval : f j (youngIterate f packOracle (1 / 10) 1 k) =
            if Ak.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then
              1 / H (eEquiv j).1.1 (eEquiv j).1.2 else 0 := by
          rw [hiter, hAk_eq]
          dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk, indArb]
          have hsum : (∑ B : SArb (Fin n) s,
              if B.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then
                (if B = Ak then (1 : ℝ) else 0) else 0) =
              if Ak.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then 1 else 0 := by
            rw [Finset.sum_eq_single Ak]
            · simp
            · intro B _ hB; simp [hB]
            · intro h; exact absurd (Finset.mem_univ Ak) h
          rw [hsum]
          split_ifs <;> simp
        rw [hstepL, hyeq j, youngWeights_succ, ← youngIterate_eq f packOracle (1 / 10) 1 k,
          hfval, div_one]
      have hout_succ : ∀ u v, (u, v) ∉ E → mwuArbWeights oracle H s (k + 1) u v = 1 := by
        intro u v hnotE
        have hnot_arc : ¬ Ak.hasArc u v := fun harc =>
          hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAk_valid u v harc⟩)
        dsimp only [mwuArbWeights]
        change (match oracle H ck s with
          | none => mwuArbWeights oracle H s k
          | some A => fun u v => mwuArbWeights oracle H s k u v *
              (1 + (1 / 10 : ℝ) * (if A.hasArc u v then 1 / H u v else 0))) u v = 1
        rw [hAk_some]
        simp [hnot_arc, hout u v hnotE]
      have hlift_succ : liftY (youngWeights f packOracle (1 / 10) 1 (k + 1)) =
          mwuArbWeights oracle H s (k + 1) := by
        ext u v
        by_cases hmem : (u, v) ∈ E
        · simp only [liftY, hmem, dite_true]
          have h1 := hyeq_succ (eEquiv.symm ⟨(u, v), hmem⟩)
          simpa using h1.symm
        · simp only [liftY, hmem, dite_false]
          exact (hout_succ u v hmem).symm
      have hiter_succ : youngIterate f packOracle (1 / 10) 1 (k + 1) =
          indArb (mwuArbIterate oracle H s (k + 1)) := by
        rw [youngIterate_eq]
        dsimp only [packOracle, mwuArbIterate]
        rw [hlift_succ]
      have hval_succ : mwuArbIterate oracle H s (k + 1) ∈ ValidArb := by
        dsimp only [mwuArbIterate]
        let c1 : Fin n → Fin n → ℝ := fun u v => mwuArbWeights oracle H s (k + 1) u v / H u v
        cases h : oracle H c1 s with
        | none =>
          obtain ⟨B, hB⟩ := hexists_valid_arb
          exact absurd hB ((horacle H c1 s).2 h B)
        | some A1 => exact ((horacle H c1 s).1 A1 h).1
      exact ⟨hyeq_succ, hout_succ, hiter_succ, hval_succ⟩
  -- Apply `lemma_packing` with `a = 0`, `ω = 1`, `γStar = 1 / lamH`, `ε = 1 / 10`
  have hbounds : ∀ j : Fin mH, ∀ x ∈ P, 0 ≤ f j x ∧ f j x ≤ 0 + 1 := by
    intro j x hx
    have hHj_pos : 0 < H (eEquiv j).1.1 (eEquiv j).1.2 := (Finset.mem_filter.mp (eEquiv j).2).2
    have hHj_ge1 : 1 ≤ H (eEquiv j).1.1 (eEquiv j).1.2 := hH_ge_one _ _ (ne_of_gt hHj_pos)
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum_nn : 0 ≤ ∑ A : SArb (Fin n) s,
        if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A else 0 :=
      Finset.sum_nonneg fun A _ => by split_ifs <;> [exact hx.1 A; exact le_rfl]
    have hsum_le1 : (∑ A : SArb (Fin n) s,
        if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A else 0) ≤ 1 := by
      calc
        (∑ A : SArb (Fin n) s, if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x A else 0)
            ≤ ∑ A : SArb (Fin n) s, x A :=
          Finset.sum_le_sum fun A _ => by split_ifs <;> [exact le_rfl; exact hx.1 A]
        _ = 1 := hx.2.2
    refine ⟨div_nonneg hsum_nn hHj_pos.le, ?_⟩
    rw [zero_add, div_le_one hHj_pos]
    exact hsum_le1.trans hHj_ge1
  have hopt : ∃ xStar ∈ P, ∀ j : Fin mH, f j xStar ≤ 1 / lamH := by
    let xStar : SArb (Fin n) s → ℝ := fun A => x₀ A / lamH
    have hxStarP : xStar ∈ P := by
      refine ⟨fun A => div_nonneg (hx₀_pack.nonneg A) hlamH_pos.le,
        fun A hA => by
          have hx0 : x₀ A = 0 := by
            by_contra hne
            exact hA (hx₀_supp A (lt_of_le_of_ne (hx₀_pack.nonneg A) (Ne.symm hne)))
          simp [xStar, hx0],
        by
          dsimp only [xStar]
          rw [← Finset.sum_div]
          have : ∑ A : SArb (Fin n) s, x₀ A = lamH := (packingValue_eq_sum x₀).symm.trans hx₀_val
          rw [this, div_self (ne_of_gt hlamH_pos)]⟩
    refine ⟨xStar, hxStarP, fun j => ?_⟩
    have hHj_pos : 0 < H (eEquiv j).1.1 (eEquiv j).1.2 := (Finset.mem_filter.mp (eEquiv j).2).2
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk, xStar]
    have hsum_eq : (∑ A : SArb (Fin n) s,
        if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x₀ A / lamH else 0) =
        (∑ A : SArb (Fin n) s, if A.hasArc (eEquiv j).1.1 (eEquiv j).1.2 then x₀ A else 0) /
          lamH := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
    rw [hsum_eq, div_le_iff₀ hHj_pos, div_le_iff₀ hlamH_pos]
    have hcap := hx₀_pack.arc_load_le (eEquiv j).1.1 (eEquiv j).1.2
    have hmul : 1 / lamH * H (eEquiv j).1.1 (eEquiv j).1.2 * lamH =
        H (eEquiv j).1.1 (eEquiv j).1.2 := by
      field_simp [ne_of_gt hlamH_pos]
    linarith only [hcap, hmul]
  have hT_ge : ((1 + (1 / 10 : ℝ)) * 1 * Real.log mH) /
      ((1 / lamH) * ((1 + (1 / 10 : ℝ)) * Real.log (1 + (1 / 10 : ℝ)) - (1 / 10 : ℝ))) ≤
      (T : ℝ) := by
    have hlog11 : (2 / 21 : ℝ) ≤ Real.log (1 + (1 / 10 : ℝ)) := by
      have h := two_mul_div_two_add_le_log_one_add (y := (1 / 10 : ℝ)) (by norm_num)
      have hnum : 2 * (1 / 10 : ℝ) / (2 + 1 / 10) = 2 / 21 := by norm_num
      linarith only [h, hnum]
    have hden_ge : (1 / 210 : ℝ) ≤
        (1 + (1 / 10 : ℝ)) * Real.log (1 + (1 / 10 : ℝ)) - (1 / 10 : ℝ) := by
      linarith only [hlog11]
    have hden_pos : 0 < (1 + (1 / 10 : ℝ)) * Real.log (1 + (1 / 10 : ℝ)) - (1 / 10 : ℝ) := by
      linarith only [hden_ge]
    have hlogm_nn : 0 ≤ Real.log mH := Real.log_nonneg (by exact_mod_cast hmH_pos)
    have hlogm_le : Real.log mH ≤ Real.log (10 * (n : ℝ) ^ 2) := by
      refine Real.log_le_log (by exact_mod_cast hmH_pos) ?_
      exact_mod_cast hmH_le
    have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hlog10_nn : 0 ≤ Real.log (10 * (n : ℝ) ^ 2) := by
      refine Real.log_nonneg ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [hn2]
    have hbound1 : ((1 + (1 / 10 : ℝ)) * 1 * Real.log mH) /
        ((1 / lamH) * ((1 + (1 / 10 : ℝ)) * Real.log (1 + (1 / 10 : ℝ)) - (1 / 10 : ℝ))) ≤
        510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2) := by
      rw [div_le_iff₀ (mul_pos (one_div_pos.mpr hlamH_pos) hden_pos)]
      have h1 : (1 + (1 / 10 : ℝ)) * 1 * Real.log mH ≤
          (11 / 10 : ℝ) * Real.log (10 * (n : ℝ) ^ 2) := by linarith only [hlogm_le]
      have h2 : (1 / 210 : ℝ) / ((11 / 5 : ℝ) * Real.sqrt n) ≤
          (1 / lamH) * ((1 + (1 / 10 : ℝ)) * Real.log (1 + (1 / 10 : ℝ)) - (1 / 10 : ℝ)) := by
        have hinv : 1 / ((11 / 5 : ℝ) * Real.sqrt n) ≤ 1 / lamH :=
          one_div_le_one_div_of_le hlamH_pos hlamH_hi
        have hmul := mul_le_mul hinv hden_ge (by norm_num) (one_div_pos.mpr hlamH_pos).le
        have heq_l : 1 / ((11 / 5 : ℝ) * Real.sqrt n) * (1 / 210 : ℝ) =
            (1 / 210 : ℝ) / ((11 / 5 : ℝ) * Real.sqrt n) := by ring
        linarith only [hmul, heq_l]
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      have h3 : (11 / 10 : ℝ) * Real.log (10 * (n : ℝ) ^ 2) ≤
          (510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2)) *
            ((1 / 210 : ℝ) / ((11 / 5 : ℝ) * Real.sqrt n)) := by
        have heq : (510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2)) *
            ((1 / 210 : ℝ) / ((11 / 5 : ℝ) * Real.sqrt n)) =
            (510 * 5 / (210 * 11) : ℝ) * Real.log (10 * (n : ℝ) ^ 2) := by
          field_simp [ne_of_gt hsqrt_pos]
        rw [heq]
        have hcoef : (11 / 10 : ℝ) ≤ 510 * 5 / (210 * 11) := by norm_num
        exact mul_le_mul_of_nonneg_right hcoef hlog10_nn
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity :
        0 ≤ 510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2))
      linarith only [h1, h3, h4]
    have hceil : 510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2) ≤ (T : ℝ) := by
      have h1 := Nat.le_ceil (510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2))
      have h2 : (⌈510 * Real.sqrt n * Real.log (10 * (n : ℝ) ^ 2)⌉₊ : ℝ) ≤ (T : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      exact h1.trans h2
    exact hbound1.trans hceil
  obtain ⟨_, hxbar_le⟩ := lemma_packing hmH_pos hP_conv hpack_oracle le_rfl one_pos
    (one_div_pos.mpr hlamH_pos) (by norm_num : (0 : ℝ) < 1 / 10) hbounds hopt hT_pos hT_ge
  -- Translate `f j xBar ≤ (11/10) / lamH` into per-edge load bound over all `(u, v)`
  have hedge_load : ∀ u v : Fin n,
      ((1 : ℝ) / (T : ℝ)) *
        (∑ k : Fin T, if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0) ≤
        ((11 / 10 : ℝ) / lamH) * H u v := by
    intro u v
    by_cases hmem : (u, v) ∈ E
    · set j : Fin mH := eEquiv.symm ⟨(u, v), hmem⟩
      have hj_eq : (eEquiv j).1 = (u, v) := by simp [j]
      have hHj_pos : 0 < H u v := (Finset.mem_filter.mp hmem).2
      have hpack_j := hxbar_le j
      have hf_eq : f j (youngAvg f packOracle (1 / 10) 1 T) =
          (((1 : ℝ) / (T : ℝ)) *
            ∑ k : Fin T, if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0) /
          H u v := by
        rw [youngAvg_eq, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
        have hterm : ∀ k : Fin T,
            f j (youngIterate f packOracle (1 / 10) 1 k.1) =
              (if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0) / H u v := by
          intro k
          rw [(hmatch k.1).2.2.1]
          dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk, indArb]
          rw [show (eEquiv j).1.1 = u from congrArg Prod.fst hj_eq,
              show (eEquiv j).1.2 = v from congrArg Prod.snd hj_eq]
          congr 1
          rw [Finset.sum_eq_single (mwuArbIterate oracle H s k.1)]
          · simp
          · intro B _ hB; simp [hB]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm, ← mul_div_assoc, ← Finset.sum_div, ← Finset.mul_sum]
      rw [hf_eq, div_le_iff₀ hHj_pos] at hpack_j
      have h11 : (1 + (1 / 10 : ℝ)) * (1 / lamH) * H u v = ((11 / 10 : ℝ) / lamH) * H u v := by
        ring
      linarith only [hpack_j, h11]
    · have hzero_each : ∀ k : Fin T, ¬ (mwuArbIterate oracle H s k.1).hasArc u v := by
        intro k harc
        have hpos := (hmatch k.1).2.2.2 u v harc
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      have hsum0 : (∑ k : Fin T,
          if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hzero_each k]
      rw [hsum0, mul_zero]
      exact mul_nonneg (by positivity) (hH_nn u v)
  -- Sum edge loads over `(SStar, SStarᶜ)` to bound the average number of crossing arcs
  have havg_cross : ((1 : ℝ) / (T : ℝ)) *
      (∑ k : Fin T, ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card :
        ℝ)) ≤ 3 / 2 := by
    have hcard_eq : ∀ k : Fin T,
        ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card : ℝ) =
          ∑ u ∈ SStar, ∑ v ∈ Finset.univ \ SStar,
            if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0 := by
      intro k
      have hset : arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar =
          (SStar ×ˢ (Finset.univ \ SStar)).filter fun e =>
            (mwuArbIterate oracle H s k.1).hasArc e.1 e.2 := by
        ext e
        simp only [mem_arborescenceCutEdges, Finset.mem_filter, Finset.mem_product,
          Finset.mem_sdiff, Finset.mem_univ, true_and, SArb.toDigraph_adj_iff]
        tauto
      rw [hset, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        split_ifs <;> simp
    simp_rw [hcard_eq]
    have hswap : ((1 : ℝ) / (T : ℝ)) *
        (∑ k : Fin T, ∑ u ∈ SStar, ∑ v ∈ Finset.univ \ SStar,
          if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0) =
        ∑ u ∈ SStar, ∑ v ∈ Finset.univ \ SStar,
          ((1 : ℝ) / (T : ℝ)) *
            (∑ k : Fin T, if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hswap]
    have hsum_le : (∑ u ∈ SStar, ∑ v ∈ Finset.univ \ SStar,
        ((1 : ℝ) / (T : ℝ)) *
          (∑ k : Fin T, if (mwuArbIterate oracle H s k.1).hasArc u v then (1 : ℝ) else 0)) ≤
        ((11 / 10 : ℝ) / lamH) * cutWeight H SStar := by
      calc
        _ ≤ ∑ u ∈ SStar, ∑ v ∈ Finset.univ \ SStar, ((11 / 10 : ℝ) / lamH) * H u v :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hedge_load u v
        _ = ((11 / 10 : ℝ) / lamH) * cutWeight H SStar := by
          simp_rw [← Finset.mul_sum, cutWeight]
    refine hsum_le.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hlamH_pos]
    have h1 : (11 / 10 : ℝ) * cutWeight H SStar ≤
        (121 / 100 : ℝ) * (p * ((minCut w : ℕ) : ℝ)) := by
      linarith only [hcutH_SStar_hi]
    have h2 : (121 / 100 : ℝ) * (p * ((minCut w : ℕ) : ℝ)) ≤
        (3 / 2 : ℝ) * ((9 / 10 : ℝ) * p * ((minCut w : ℕ) : ℝ)) := by
      have hp_lam_pos : 0 < p * ((minCut w : ℕ) : ℝ) := mul_pos hp0 hlamR_pos
      linarith only [hp_lam_pos]
    linarith only [h1, h2, hlamH_lo]
  -- Markov's inequality on `|A_k ∩ ∂SStar| ≥ 1`: at most `T / 2` iterates have `≥ 2` crossings
  set GoodIdx : Finset (Fin T) :=
    Finset.univ.filter fun k : Fin T => KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar
  set BadIdx : Finset (Fin T) :=
    Finset.univ.filter fun k : Fin T => ¬ KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar
  have hpart_card : GoodIdx.card + BadIdx.card = T := by
    have hdisj : Disjoint GoodIdx BadIdx := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
    have hunion : GoodIdx ∪ BadIdx = Finset.univ := by
      ext k; simp only [GoodIdx, BadIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hsum_ge : (T : ℝ) + (BadIdx.card : ℝ) ≤
      ∑ k : Fin T,
        ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card : ℝ) := by
    have hterm_ge : ∀ k : Fin T,
        (1 : ℝ) + (if k ∈ BadIdx then (1 : ℝ) else 0) ≤
          ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card : ℝ) := by
      intro k
      have hge1 := one_le_card_arborescenceCutEdges
        (mwuArbIterate oracle H s k.1).isSArborescence hSStar_cut
      by_cases hk : k ∈ BadIdx
      · have hnot1 : ¬ KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar :=
          (Finset.mem_filter.mp hk).2
        have hge2 :
            2 ≤ (arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card := by
          rw [kRespects_iff] at hnot1
          omega
        simp only [hk, ite_true]
        exact_mod_cast hge2
      · simp only [hk, ite_false, add_zero]
        exact_mod_cast hge1
    calc
      (T : ℝ) + (BadIdx.card : ℝ)
          = ∑ k : Fin T, ((1 : ℝ) + if k ∈ BadIdx then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ k : Fin T,
          ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card : ℝ) :=
        Finset.sum_le_sum fun k _ => hterm_ge k
  have hBad_le : (BadIdx.card : ℝ) ≤ (T : ℝ) / 2 := by
    have hmul : (T : ℝ) + (BadIdx.card : ℝ) ≤ (3 / 2 : ℝ) * (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left havg_cross hT_Rpos.le
      have hcancel : (T : ℝ) * (((1 : ℝ) / (T : ℝ)) *
          ∑ k : Fin T,
            ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card : ℝ)) =
          ∑ k : Fin T,
            ((arborescenceCutEdges (mwuArbIterate oracle H s k.1).toDigraph SStar).card : ℝ) := by
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hT_Rpos), one_mul]
      linarith only [hsum_ge, h1, hcancel]
    linarith only [hmul]
  have hpartR : (GoodIdx.card : ℝ) + (BadIdx.card : ℝ) = (T : ℝ) := by exact_mod_cast hpart_card
  have hGood_ge : (T : ℝ) / 2 ≤ (GoodIdx.card : ℝ) := by linarith only [hBad_le, hpartR]
  convert hGood_ge using 3
  ext k
  simp [GoodIdx]

/-- Randomized Section 4 distribution `treePackingPMF`: samples a cut sparsifier
`H ~ sparsifyPMF`, runs `T = treePackingRounds n` rounds of MWU with `oracle`, and samples
`L` spanning `s`-arborescences independently and uniformly from the `T` MWU iterates.
(`main.tex:209-212, 263-279`) -/
noncomputable def treePackingPMF {n : ℕ} (hn : 1 ≤ n)
    (oracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) → Option (SArb (Fin n) s))
    (w : Fin n → Fin n → ℕ) (lamHat : ℝ) (s : Fin n) (L : ℕ) :
    PMF (Fin L → SArb (Fin n) s) :=
  let T := treePackingRounds n
  have : Nonempty (Fin T) := ⟨⟨0, one_le_treePackingRounds n⟩⟩
  (sparsifyPMF hn w lamHat (1 / 10)).bind fun H =>
    (pi (fun _ : Fin L => uniformOfFintype (Fin T))).map fun idx l =>
      mwuArbIterate oracle H s (idx l).1

/-- **Lemma `thm:tree-packing` (`main.tex:209-212, 263-279`)**:
Given a weighted digraph `w` on `Fin n` (`n ≥ 2`) with positive mincut `λ = minCut w`, an
estimate `lamHat ∈ [λ, 2λ]`, a vertex `s ∈ SStar` on the source side of an unbalanced global mincut
`SStar` with `min(|SStar|, |SStarᶜ|) ≤ sparsifyTheta (1/10) * √n / log n`, any valid min-cost
`s`-arborescence oracle `oracle` (e.g. `edmondsMinArbOracle n`), and sample count `L`, the
distribution `treePackingPMF` uses `T = treePackingRounds n = O(√n log n)` oracle calls and returns
`L` spanning `s`-arborescences such that at least one is 1-respected by `SStar` with probability at
least `1 - 4 * exp(-√n / 4800) - (1 / 2) ^ L`. -/
theorem lemma_tree_packing {n : ℕ} (hn : 2 ≤ n)
    {oracle : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (s : Fin n) → Option (SArb (Fin n) s)}
    (horacle : IsMinArbOracle n oracle)
    (w : Fin n → Fin n → ℕ) (hlam_pos : 0 < minCut w)
    {lamHat : ℝ} (hlamHat_lo : ((minCut w : ℕ) : ℝ) ≤ lamHat)
    (hlamHat_hi : lamHat ≤ 2 * ((minCut w : ℕ) : ℝ))
    {s : Fin n} {SStar : Finset (Fin n)}
    (hSStar_min : IsGlobalMinCut w SStar) (hs : s ∈ SStar)
    (hSStar_unbal : (min SStar.card (Finset.univ \ SStar).card : ℝ) ≤
      sparsifyTheta (1 / 10) * Real.sqrt n / Real.log n)
    (L : ℕ) :
    1 - 4 * Real.exp (-(Real.sqrt n / 4800)) - (1 / 2 : ℝ) ^ L ≤
      ((treePackingPMF (by omega : 1 ≤ n) oracle w lamHat s L).toOuterMeasure
        {As | ∃ l : Fin L, KRespects (As l).toDigraph 1 SStar}).toReal := by
  classical
  have hn1 : 1 ≤ n := by omega
  set T : ℕ := treePackingRounds n
  have hT_pos : 1 ≤ T := one_le_treePackingRounds n
  have hT_Rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have : Nonempty (Fin T) := ⟨⟨0, hT_pos⟩⟩
  set Psp := sparsifyPMF hn1 w lamHat (1 / 10)
  set Pidx := pi (fun _ : Fin L => uniformOfFintype (Fin T))
  set p := sparsifyParam n lamHat
  obtain ⟨⟨hp0, _, hp_lam⟩, hsupp, hsp_prob⟩ :=
    lemma_sparsification hn w hlam_pos hlamHat_lo hlamHat_hi
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  have hexp_eq : (1 / 10 : ℝ) ^ 2 * Real.sqrt n / 48 = Real.sqrt n / 4800 := by ring
  rw [hexp_eq] at hsp_prob
  -- For every good `H` in support of `Psp`, the conditional failure probability is `≤ (1/2)^L`
  have hcond_good : ∀ H : Fin n → Fin n → ℝ,
      H ∈ Psp.support → IsGoodSparsifier w p (1 / 10) H →
      1 - (1 / 2 : ℝ) ^ L ≤
        ((Pidx.map fun idx l => mwuArbIterate oracle H s (idx l).1).toOuterMeasure
          {As | ∃ l : Fin L, KRespects (As l).toDigraph 1 SStar}).toReal := by
    intro H hH_supp hH_good
    obtain ⟨hH_edges, hH_nn, hH_ge1⟩ := hsupp H hH_supp
    have hhalf := mwuArbIterate_half_oneRespects hn horacle w hlam_pos hSStar_min hs hSStar_unbal
      hp0 hp_lam hH_nn hH_ge1 hH_edges hH_good
    set BadIdx : Finset (Fin T) :=
      Finset.univ.filter fun k : Fin T =>
        ¬ KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar
    set GoodIdx : Finset (Fin T) :=
      Finset.univ.filter fun k : Fin T =>
        KRespects (mwuArbIterate oracle H s k.1).toDigraph 1 SStar
    have hBad_card : (BadIdx.card : ℝ) ≤ (T : ℝ) / 2 := by
      have hdisj : Disjoint GoodIdx BadIdx := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
      have hunion : GoodIdx ∪ BadIdx = Finset.univ := by
        ext k; simp only [GoodIdx, BadIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      have hpart := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hpart
      have hpartR : (GoodIdx.card : ℝ) + (BadIdx.card : ℝ) = (T : ℝ) := by exact_mod_cast hpart
      linarith only [hhalf, hpartR]
    -- Compute `Pidx(all L indices in BadIdx) = (|BadIdx| / T)^L ≤ (1/2)^L`
    let AllBad : Set (Fin L → Fin T) := {idx | ∀ l : Fin L, idx l ∈ BadIdx}
    have hAllBad_prob : (Pidx.toOuterMeasure AllBad).toReal ≤ (1 / 2 : ℝ) ^ L := by
      have hsum_eq : (Pidx.toOuterMeasure AllBad).toReal =
          ∏ _l : Fin L, ∑ k : Fin T,
            if k ∈ BadIdx then (uniformOfFintype (Fin T) k).toReal else 0 := by
        rw [toOuterMeasure_apply_toReal, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases h : idx ∈ AllBad
        · have hall : ∀ l : Fin L, idx l ∈ BadIdx := h
          simp only [h, ite_true]
          rw [show (Pidx idx).toReal = ∏ l : Fin L, (uniformOfFintype (Fin T) (idx l)).toReal by
            dsimp only [Pidx]
            rw [pi_apply, ENNReal.toReal_prod]]
          refine Finset.prod_congr rfl fun l _ => by simp [hall l]
        · simp only [h, ite_false]
          have hex : ∃ l : Fin L, idx l ∉ BadIdx := by
            by_contra hall; push Not at hall; exact h hall
          obtain ⟨l₀, hl₀⟩ := hex
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])
      rw [hsum_eq]
      have heach : (∑ k : Fin T,
          if k ∈ BadIdx then (uniformOfFintype (Fin T) k).toReal else 0) ≤ 1 / 2 := by
        have hunif : ∀ k : Fin T, (uniformOfFintype (Fin T) k).toReal = 1 / (T : ℝ) := by
          intro k
          simp [uniformOfFintype, ENNReal.toReal_inv]
        simp_rw [hunif]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ hT_Rpos]
        linarith only [hBad_card]
      have hnn : 0 ≤ ∑ k : Fin T,
          if k ∈ BadIdx then (uniformOfFintype (Fin T) k).toReal else 0 :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ hnn heach L
    -- Pass to complement via `PMF.toOuterMeasure_map_apply`
    rw [PMF.toOuterMeasure_map_apply]
    have hcompl_eq : (fun idx l => mwuArbIterate oracle H s (idx l).1) ⁻¹'
        {As | ∃ l : Fin L, KRespects (As l).toDigraph 1 SStar} = AllBadᶜ := by
      ext idx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, AllBad, BadIdx,
        Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
    rw [hcompl_eq]
    have hadd := toOuterMeasure_toReal_add_compl Pidx AllBad
    linarith only [hAllBad_prob, hadd]
  -- Combine `Psp` and conditional bound via `PMF.toOuterMeasure_bind_apply`
  let GoodH : Set (Fin n → Fin n → ℝ) := {H | IsGoodSparsifier w p (1 / 10) H}
  let GoodAs : Set (Fin L → SArb (Fin n) s) :=
    {As | ∃ l : Fin L, KRespects (As l).toDigraph 1 SStar}
  have hbind : ((treePackingPMF hn1 oracle w lamHat s L).toOuterMeasure GoodAs).toReal ≥
      (Psp.toOuterMeasure GoodH).toReal * (1 - (1 / 2 : ℝ) ^ L) := by
    have hbind_enn : (treePackingPMF hn1 oracle w lamHat s L).toOuterMeasure GoodAs =
        ∑' H, Psp H *
          (Pidx.map fun idx l => mwuArbIterate oracle H s (idx l).1).toOuterMeasure GoodAs := by
      dsimp only [treePackingPMF, Psp, Pidx]
      exact PMF.toOuterMeasure_bind_apply _ _ GoodAs
    have hfin_supp : Set.Finite Psp.support :=
      sparsifyPMF_support_finite hn1 w lamHat (1 / 10)
    set SuppFin : Finset (Fin n → Fin n → ℝ) := hfin_supp.toFinset
    have htsum_eq : ∑' H, Psp H *
        (Pidx.map fun idx l => mwuArbIterate oracle H s (idx l).1).toOuterMeasure GoodAs =
        ∑ H ∈ SuppFin, Psp H *
          (Pidx.map fun idx l => mwuArbIterate oracle H s (idx l).1).toOuterMeasure GoodAs := by
      refine tsum_eq_sum fun H hH => ?_
      have hnot : H ∉ Psp.support := fun hm => hH (hfin_supp.mem_toFinset.mpr hm)
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    have hgood_eq : Psp.toOuterMeasure GoodH =
        ∑ H ∈ SuppFin, if H ∈ GoodH then Psp H else 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_sum fun H hH => ?_
      have hnot : H ∉ Psp.support := fun hm => hH (hfin_supp.mem_toFinset.mpr hm)
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [Set.indicator, hnot]
    have htoReal_bind : ((treePackingPMF hn1 oracle w lamHat s L).toOuterMeasure GoodAs).toReal =
        ∑ H ∈ SuppFin, (Psp H).toReal *
          ((Pidx.map fun idx l => mwuArbIterate oracle H s (idx l).1).toOuterMeasure
            GoodAs).toReal := by
      rw [hbind_enn, htsum_eq, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun H _ => ENNReal.toReal_mul
      · intro H _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top Psp H) (toOuterMeasure_ne_top _ _)
    have htoReal_good : (Psp.toOuterMeasure GoodH).toReal =
        ∑ H ∈ SuppFin, if H ∈ GoodH then (Psp H).toReal else 0 := by
      rw [hgood_eq, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun H _ => by split_ifs <;> simp
      · intro H _
        split_ifs
        · exact PMF.apply_ne_top Psp H
        · exact ENNReal.zero_ne_top
    rw [htoReal_bind, htoReal_good, Finset.sum_mul]
    refine Finset.sum_le_sum fun H hH => ?_
    by_cases hg : H ∈ GoodH
    · simp only [hg, ite_true]
      exact mul_le_mul_of_nonneg_left
        (hcond_good H (hfin_supp.mem_toFinset.mp hH) hg) ENNReal.toReal_nonneg
    · simp only [hg, ite_false, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  -- Combine `(1 - a) * (1 - b) ≥ 1 - a - b`
  have h1 : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  have h2 : (1 / 2 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (Psp.toOuterMeasure GoodH).toReal ≤ 1 := by
    have hadd := toOuterMeasure_toReal_add_compl Psp GoodH
    linarith [ENNReal.toReal_nonneg (a := Psp.toOuterMeasure GoodHᶜ)]
  have h4 : (1 - 4 * Real.exp (-(Real.sqrt n / 4800))) * (1 - (1 / 2 : ℝ) ^ L) ≤
      (Psp.toOuterMeasure GoodH).toReal * (1 - (1 / 2 : ℝ) ^ L) :=
    mul_le_mul_of_nonneg_right hsp_prob (by linarith)
  have h5 : 1 - 4 * Real.exp (-(Real.sqrt n / 4800)) - (1 / 2 : ℝ) ^ L ≤
      (1 - 4 * Real.exp (-(Real.sqrt n / 4800))) * (1 - (1 / 2 : ℝ) ^ L) := by
    have hprod : 0 ≤ 4 * Real.exp (-(Real.sqrt n / 4800)) * (1 / 2 : ℝ) ^ L := by positivity
    linarith
  linarith

end TreePacking

end Papers.arxiv_2104_07898
