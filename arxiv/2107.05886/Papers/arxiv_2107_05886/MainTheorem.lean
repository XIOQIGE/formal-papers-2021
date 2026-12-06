module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Consistency
public import Papers.arxiv_2107_05886.Defs
public import Papers.arxiv_2107_05886.Minions
public import Papers.arxiv_2107_05886.Probabilistic
public import Papers.arxiv_2107_05886.WidthTransfer

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem, WNU Implication, and Width vs. Sherali-Adams Separation

Formalizes Section 4.4 (Settings of parameters), **Theorem 3 (`the:main`)**, **Corollary 2
(`cor:wnus`)**, the **Unlabeled Lemma** on `(2-IN-4, 4-NAE)`, **Lemma 2 (`le:ExNAE`)**, and
**Corollary 3 (`cor:separation`)** of Albert Atserias and Víctor Dalmau, *Promise Constraint
Satisfaction and Width* (`arXiv:2107.05886`, Sections 3.3–3.5 and 4.4, `main.tex:1028–1248,
1700–1754`).
-/

public section

namespace Papers.arxiv_2107_05886

open Filter Topology

/-! ### Section 4.4: Parameter Settings and Single-Relation Lower Bound -/

/-- Geometric series upper bound `∑_{v=1}^M (1/4)^v < 1/3`. -/
theorem sum_quarter_pow_lt_one_third (M : ℕ) :
    ∑ v ∈ Finset.Icc 1 M, ((1 : ℝ) / 4) ^ v < 1 / 3 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext v
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    -- Prove the sharper exact identity `∑_{v=1}^M (1/4)^v = (1 - (1/4)^M) / 3`.
    suffices h : ∀ N : ℕ, ∑ v ∈ Finset.Icc 1 N, ((1 : ℝ) / 4) ^ v = (1 - ((1 : ℝ) / 4) ^ N) / 3 by
      rw [h (m + 1)]
      have hpos : (0 : ℝ) < ((1 : ℝ) / 4) ^ (m + 1) := by positivity
      linarith
    intro N
    induction N with
    | zero => simp
    | succ k ihk =>
      have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), ihk, pow_succ]
      ring

/-- Helper: `1/2 ≤ Real.log 2`. -/
private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-((1 : ℝ) / 2)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hpos := Real.exp_pos ((1 : ℝ) / 2)
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc
    (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

/-- **Section 4.4 Core Theorem (Single-Relation Sublinear Width Lower Bound with Linear Edge
Density)**: Given `r ≥ 2`, finite nonempty `S`, finite `T` with `|T| ≥ 2`, Assumption A1 on `S`,
and Assumption A2 (`¬ T.IsReflexive`), there exists a linear edge-density constant `C : ℕ`
(depending only on `r, |T|`) such that for EVERY sublinear function `k(n) = o(n)` and every
`N₀`, there exists `n ≥ N₀` and an `r`-ary instance `I` on `Fin n` with at most `C * n` tuples
such that `I ≤_{k(n)} S` and `I ↛ T`. -/
theorem exists_consistent_nonhomomorphic_linearEdges {r : ℕ} {D₁ D₂ : Type*}
    [Finite D₁] [Nonempty D₁] [Fintype D₂]
    (S : RelStructure (singleRelSig r) D₁) (T : RelStructure (singleRelSig r) D₂)
    (hr : 2 ≤ r) (hq : 2 ≤ Fintype.card D₂)
    (hA1 : ∀ U ∈ binaryProjs (S.rel ()), ∀ V ∈ binaryProjs (S.rel ()), relComp U V = Set.univ)
    (hA2 : ¬ T.IsReflexive) :
    ∃ C : ℕ, ∀ (k : ℕ → ℕ),
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) →
      ∀ N₀ : ℕ, ∃ (n : ℕ) (I : RelStructure (singleRelSig r) (Fin n)),
        N₀ ≤ n ∧ Nat.card (I.rel ()) ≤ C * n ∧ KConsistent I S (k n) ∧ ¬ HasHom I T := by
  let _ := Fintype.ofFinite D₁
  let p : ℕ := Fintype.card D₁
  let q : ℕ := Fintype.card D₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Fintype.card_pos (α := D₁)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
  let δ : ℝ := 1 / (((r + 1 : ℕ) : ℝ) * ((3 * r + 1 : ℕ) : ℝ))
  have hδpos : 0 < δ := by positivity
  let β : ℝ := (1 + δ) / ((r - 1 : ℕ) : ℝ)
  have hβpos : 0 < β := by positivity
  let d : ℝ := (r : ℝ) ^ r * (q : ℝ) ^ (r - 1) * Real.log (2 * (q : ℝ))
  have hlog2q : (1 : ℝ) / 2 ≤ Real.log (2 * (q : ℝ)) := by
    have h2le : (2 : ℝ) ≤ 2 * (q : ℝ) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    exact half_le_log_two.trans (Real.log_le_log (by norm_num) h2le)
  have hd1 : 1 ≤ d := by
    have hrpow : (4 : ℝ) ≤ (r : ℝ) ^ r := by
      have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
        _ ≤ (r : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) h2r r
    have hqpow : (2 : ℝ) ≤ (q : ℝ) ^ (r - 1) := by
      have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (q : ℝ) ^ (r - 1) := pow_le_pow_left₀ (by norm_num) h2q (r - 1)
    dsimp only [d]
    have h8 : (8 : ℝ) ≤ (r : ℝ) ^ r * (q : ℝ) ^ (r - 1) := by nlinarith
    nlinarith
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  let K : ℝ := d ^ β * Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) * β ^ (-β)
  have hKpos : 0 < K := by positivity
  let α₁ : ℝ := (β / d) ^ (1 / ((r - 1 : ℕ) : ℝ)) *
    ((r : ℝ) / Real.exp 1) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ))
  let α₂ : ℝ := (1 / (4 * K)) ^ (1 / δ)
  let α : ℝ := min α₁ α₂
  have hαpos : 0 < α := lt_min (by positivity) (by positivity)
  have hC3 : α ≤ α₁ := min_le_left _ _
  have hαK : α ^ δ * K ≤ 1 / 4 := by
    have hαle2 : α ≤ α₂ := min_le_right _ _
    have hpow : α ^ δ ≤ α₂ ^ δ := Real.rpow_le_rpow hαpos.le hαle2 hδpos.le
    have hα2δ : α₂ ^ δ = 1 / (4 * K) := by
      dsimp only [α₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδpos.ne', Real.rpow_one]
    rw [hα2δ] at hpow
    calc
      α ^ δ * K ≤ (1 / (4 * K)) * K := mul_le_mul_of_nonneg_right hpow hKpos.le
      _ = 1 / 4 := by field_simp [hKpos.ne']
  -- Constant `C := ⌈4 * d⌉₊` depends only on `r` and `q = |D₂|`.
  refine ⟨⌈4 * d⌉₊, fun k hk N₀ ↦ ?_⟩
  let ε : ℝ := α * β * δ / (p : ℝ)
  have hεpos : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hk ε hεpos
  let n : ℕ := max (max N₀ N₁) (max 4 ⌈d⌉₊)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnd_nat : ⌈d⌉₊ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdn : d ≤ (n : ℝ) ^ (r - 1) := by
    have hle1 : d ≤ (n : ℝ) := (Nat.le_ceil d).trans (by exact_mod_cast hnd_nat)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    calc
      d ≤ (n : ℝ) := hle1
      _ = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ (r - 1) := pow_le_pow_right₀ hn_ge1 (by omega)
  have hkn_le : (k n : ℝ) ≤ ε * (n : ℝ) := by
    have hdist := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact ((div_lt_iff₀ hnpos).mp hdist).le
  let c : ℝ := (k n : ℝ) * (p : ℝ) / δ
  have hC5 : c / (α * β) ≤ (n : ℝ) := by
    have heq : c / (α * β) = (k n : ℝ) / ε := by
      dsimp only [c, ε]
      field_simp [hδpos.ne', hαpos.ne', hβpos.ne', hp_pos.ne']
    rw [heq, div_le_iff₀ hεpos]
    linarith
  -- Bound `p₁(r, d, n, q) = (1/2)^n ≤ 1/16`.
  have hp1_le : p1 r d n q ≤ 1 / 16 := by
    have hp1_eq : p1 r d n q = ((1 : ℝ) / 2) ^ n := by
      rw [p1_eq_pow]
      dsimp only [d]
      congr 1
      have harg : -((r : ℝ) ^ r * (q : ℝ) ^ (r - 1) * Real.log (2 * (q : ℝ))) /
          ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)) = -Real.log (2 * (q : ℝ)) := by
        field_simp [hr_pos.ne', hq_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hq_pos.ne']
    rw [hp1_eq]
    calc
      ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn4
      _ = 1 / 16 := by norm_num
  -- Bound `p₂(r, d, n, α, β) < 1/3` since every term `v ≤ α n` satisfies `p2Term ≤ (1/4)^v`.
  have hp2_lt : p2 r d n α β < 1 / 3 := by
    have hterm : ∀ v ∈ Finset.Icc 1 ⌊α * (n : ℝ)⌋₊, p2Term r d n β v ≤ ((1 : ℝ) / 4) ^ v := by
      intro v hv
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
      have hvα : (v : ℝ) ≤ α * (n : ℝ) :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2
      have hvn : (v : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hnpos).mpr hvα
      have hexp_eq : (1 : ℝ) - ((r - 1 : ℕ) : ℝ) * β = -δ := by
        dsimp only [β]
        field_simp [hr1_pos.ne']
        ring
      have hbase_eq : ((n : ℝ) / (v : ℝ)) ^ (1 - ((r - 1 : ℕ) : ℝ) * β) * d ^ β *
          Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) * β ^ (-β) =
          ((v : ℝ) / (n : ℝ)) ^ δ * K := by
        rw [hexp_eq, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        dsimp only [K]
        ring
      have hbase_le : ((v : ℝ) / (n : ℝ)) ^ δ * K ≤ 1 / 4 := by
        have h1 : ((v : ℝ) / (n : ℝ)) ^ δ ≤ α ^ δ :=
          Real.rpow_le_rpow (by positivity) hvn hδpos.le
        exact (mul_le_mul_of_nonneg_right h1 hKpos.le).trans hαK
      exact p2Term_le_pow (by positivity) (by positivity) (hbase_eq ▸ hbase_le)
    exact (Finset.sum_le_sum hterm).trans_lt (sum_quarter_pow_lt_one_third ⌊α * (n : ℝ)⌋₊)
  have hC7' : p1 r d n q + p2 r d n α β + 1 / 4 < 1 := by linarith
  obtain ⟨H, hnoHom, hsparse, hedges⟩ :=
    exists_sparse_nonhomomorphic_linearEdges T hA2 hr hq hn1 hβpos hαpos hC3 hd1 hdn hC7'
  have hcons : KConsistent (hypergraphStruct H) S (k n) :=
    kConsistent_of_sparse hr hA1 hδpos le_rfl hβpos le_rfl hαpos le_rfl hC5 hsparse
  have hedges_nat : Nat.card ((hypergraphStruct H).rel ()) ≤ ⌈4 * d⌉₊ * n := by
    have hceil : 4 * d * (n : ℝ) ≤ (⌈4 * d⌉₊ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) hnpos.le
    have hR : (Nat.card ((hypergraphStruct H).rel ()) : ℝ) ≤ ((⌈4 * d⌉₊ * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact hedges.trans hceil
    exact_mod_cast hR
  exact ⟨n, hypergraphStruct H, hnN₀, hedges_nat, hcons, hnoHom⟩

/-! ### Multi-Relation Reduction (`main.tex:1234–1248`) and Theorem 3 (`the:main`) -/

/-- Projecting a single-relation instance `I'` over `singleRelSig (totalArity σ)` to a `σ`-instance
`I` on the same domain `Fin n` preserves sublinear width (`I' ≤_{k + totalArity σ} prodStruct S ⇒
I ≤_k S`) and reflects homomorphisms (`I → T ⇒ I' → prodStruct T`). -/
theorem hasSublinearWidth_prodStruct {σ : RelSignature} {D₁ D₂ : Type*}
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hsub : HasSublinearWidth S T) :
    HasSublinearWidth (prodStruct S) (prodStruct T) := by
  classical
  rcases hsub with ⟨k, hko, hkw⟩
  let r := totalArity σ
  refine ⟨fun n ↦ k n + r, ?_, ?_⟩
  · -- `(k n + r) / n = k n / n + r / n → 0 + 0 = 0`.
    have hconst : Tendsto (fun n : ℕ ↦ (r : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) / ε)
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have hlt : (r : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
      exact (div_lt_iff₀ hnpos).mpr (by linarith [(div_lt_iff₀ hε).mp hlt])
    have hadd := hko.add hconst
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    push_cast
    rw [add_div]
  · intro n I' hcons'
    let I : RelStructure σ (Fin n) :=
      { rel := fun R ↦ {u | ∃ t ∈ I'.rel (), ∀ i : Fin (σ.arity R),
          u i = t (sigmaFinEquiv σ ⟨R, i⟩)} }
    -- Show `I ≤_{k n} S` from `I' ≤_{k n + r} prodStruct S`.
    have hcons : KConsistent I S (k n) := by
      rcases hcons' with ⟨H', hH'⟩
      let H : Set (Fin n → Option D₁) := {h ∈ H' | (partialDom h).card ≤ k n}
      refine ⟨H, ?_, ?_, ?_, ?_⟩
      · exact ⟨fun _ ↦ none, hH'.empty_mem, by simp⟩
      · rintro h ⟨hh', hcard⟩ R u s ⟨t, htI', hut⟩ hus
        have hcard_ext : (partialDom h ∪ Finset.univ.image t).card ≤ k n + r := by
          calc
            (partialDom h ∪ Finset.univ.image t).card
                ≤ (partialDom h).card + (Finset.univ.image t).card := Finset.card_union_le _ _
            _ ≤ k n + (Finset.univ : Finset (Fin r)).card :=
                  Nat.add_le_add hcard Finset.card_image_le
            _ = k n + r := by simp
        obtain ⟨h1, hh1, hext1, hdom1⟩ := hH'.extend_finset hh' (Finset.univ.image t) hcard_ext
        have htot : ∀ j : Fin r, ∃ a : D₁, h1 (t j) = some a := fun j ↦ by
          have hj : t j ∈ partialDom h1 := by rw [hdom1]; simp
          exact Option.isSome_iff_exists.mp (mem_partialDom.mp hj)
        choose s' hs' using htot
        have hs'mem : s' ∈ prodRel S := hH'.isPartialHom h1 hh1 () t s' htI' hs'
        have hseq : s = fun i ↦ s' (sigmaFinEquiv σ ⟨R, i⟩) := by
          ext i
          have h1i := hext1 (u i) (s i) (hus i)
          rw [hut i, hs' (sigmaFinEquiv σ ⟨R, i⟩)] at h1i
          exact (Option.some.inj h1i).symm
        rw [hseq]
        exact hs'mem R
      · rintro h ⟨hh', hcard⟩ X
        refine ⟨hH'.restrict_mem h hh' X, ?_⟩
        refine le_trans (Finset.card_le_card ?_) hcard
        intro x hx
        exact (mem_partialDom_restrictPartial.mp hx).2
      · rintro h ⟨hh', _⟩ hlt x hx
        obtain ⟨a, ha⟩ := hH'.extend_mem h hh' (by dsimp only; omega) x hx
        refine ⟨a, ha, ?_⟩
        have hdom_upd : partialDom (updatePartial h x a) = insert x (partialDom h) := by
          ext y
          simp only [mem_partialDom, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [updatePartial_of_ne h hyx, hyx]
        rw [hdom_upd, Finset.card_insert_of_notMem (by rw [mem_partialDom, hx]; simp)]
        omega
    obtain ⟨f⟩ := hkw n I hcons
    refine ⟨⟨f.toFun, fun ⟨⟩ t ht R ↦ ?_⟩⟩
    exact f.map_rel R (fun i ↦ t (sigmaFinEquiv σ ⟨R, i⟩)) ⟨t, ht, fun _ ↦ rfl⟩

/-- `T` is reflexive iff `prodStruct T` is reflexive. -/
theorem isReflexive_prodStruct_iff {σ : RelSignature} {D : Type*} (T : RelStructure σ D) :
    (prodStruct T).IsReflexive ↔ T.IsReflexive := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun R ↦ ha () R⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, fun ⟨⟩ R ↦ ha R⟩

/-- Binary projections of any single-relation structure coincide with `binaryProjs (S.rel ())`. -/
theorem structBinaryProjs_singleRel {r : ℕ} {D : Type*} (S : RelStructure (singleRelSig r) D) :
    structBinaryProjs S = binaryProjs (S.rel ()) := by
  have hS : S = RelStructure.ofSingleRel (S.rel ()) := by
    cases S with
    | mk rel =>
      congr 1
  conv_lhs => rw [hS]
  exact structBinaryProjs_ofSingleRel (S.rel ())

/-- **Theorem 3 (`the:main`, `main.tex:1028–1036`, general signature with `2 ≤ totalArity σ`)**:
If a finite nonempty PCSP template `(S, T)` over a signature of total arity `≥ 2` has sublinear
width and satisfies `U ∘ V = S²` for all `U, V ∈ 𝒢(S)`, then `T` is reflexive. -/
theorem reflexive_of_sublinearWidth_arity_ge_two {σ : RelSignature} {D₁ D₂ : Type*}
    [Finite D₁] [Nonempty D₁] [Finite D₂]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hST : HasHom S T)
    (hr : 2 ≤ totalArity σ)
    (hsub : HasSublinearWidth S T)
    (hA1 : ∀ U ∈ structBinaryProjs S, ∀ V ∈ structBinaryProjs S, relComp U V = Set.univ) :
    T.IsReflexive := by
  let _ := Fintype.ofFinite D₁
  let _ := Fintype.ofFinite D₂
  by_contra hnot
  have hsub' : HasSublinearWidth (prodStruct S) (prodStruct T) := hasSublinearWidth_prodStruct hsub
  have hA1' : ∀ U ∈ binaryProjs ((prodStruct S).rel ()),
      ∀ V ∈ binaryProjs ((prodStruct S).rel ()), relComp U V = Set.univ := hA1
  have hA2' : ¬ (prodStruct T).IsReflexive := fun h ↦ hnot ((isReflexive_prodStruct_iff T).mp h)
  -- Show `2 ≤ Fintype.card D₂` from `hST`, `Nonempty D₁`, `hA1'`, `hr`, and `¬ T.IsReflexive`.
  have hq : 2 ≤ Fintype.card D₂ := by
    rcases hST with ⟨f⟩
    obtain ⟨d₁⟩ := ‹Nonempty D₁›
    have hD₂ne : Nonempty D₂ := ⟨f d₁⟩
    have hpos : 1 ≤ Fintype.card D₂ := Fintype.card_pos
    by_contra hlt
    have hcard1 : Fintype.card D₂ = 1 := by omega
    have hsubsing : Subsingleton D₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨tS, htS, _⟩ := unary_proj_surj_of_A1 (S := prodStruct S) hr hA1' ⟨0, by omega⟩ d₁
    apply hnot
    refine ⟨f d₁, fun R ↦ ?_⟩
    have htT : (f.toFun ∘ fun i : Fin (σ.arity R) ↦ tS (sigmaFinEquiv σ ⟨R, i⟩)) ∈ T.rel R :=
      f.map_rel R _ (htS R)
    convert htT using 1
  obtain ⟨C, hC⟩ :=
    exists_consistent_nonhomomorphic_linearEdges (prodStruct S) (prodStruct T) hr hq hA1' hA2'
  rcases hsub' with ⟨k, hko, hkw⟩
  obtain ⟨n, I, _, _, hcons, hnoHom⟩ := hC k hko 0
  exact hnoHom (hkw n I hcons)

/-- **Theorem 3 (`the:main`, `main.tex:1028–1036`, full statement covering all signatures)**:
Let `(S, T)` be a finite nonempty PCSP template (with nonempty relations whenever
`totalArity σ < 2`) that has sublinear width. If `U ∘ V = S²` for all `U, V ∈ 𝒢(S)`, then `T` is
reflexive. -/
theorem reflexive_of_sublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    [Finite D₁] [Nonempty D₁] [Finite D₂]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hST : HasHom S T)
    (hr : 2 ≤ totalArity σ ∨ ∀ R : σ.Sym, (T.rel R).Nonempty)
    (hsub : HasSublinearWidth S T)
    (hA1 : ∀ U ∈ structBinaryProjs S, ∀ V ∈ structBinaryProjs S, relComp U V = Set.univ) :
    T.IsReflexive := by
  classical
  by_cases hr2 : 2 ≤ totalArity σ
  · exact reflexive_of_sublinearWidth_arity_ge_two hST hr2 hsub hA1
  · have hTne : ∀ R : σ.Sym, (T.rel R).Nonempty := hr.resolve_left hr2
    rcases hST with ⟨f⟩
    obtain ⟨d₁⟩ := ‹Nonempty D₁›
    by_cases h0 : totalArity σ = 0
    · refine ⟨f d₁, fun R ↦ ?_⟩
      have har0 : σ.arity R = 0 := by
        have hle : σ.arity R ≤ totalArity σ :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ R)
        omega
      rcases hTne R with ⟨t, ht⟩
      convert ht using 1
      ext i
      exact Fin.elim0 (har0 ▸ i)
    · -- `totalArity σ = 1`: unique symbol `R₀` has arity `1`, all others have arity `0`.
      have h1 : totalArity σ = 1 := by omega
      have hexR₀ : ∃ R₀ : σ.Sym, σ.arity R₀ = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ R : σ.Sym, σ.arity R = 0 := fun R ↦ by
          have hle : σ.arity R ≤ totalArity σ :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ R)
          have hne1 := hno R
          omega
        have hsum0 : totalArity σ = 0 := totalArity_eq_zero_of_forall hall0
        omega
      rcases hexR₀ with ⟨R₀, hR₀⟩
      rcases hTne R₀ with ⟨t₀, ht₀⟩
      refine ⟨t₀ ⟨0, by omega⟩, fun R ↦ ?_⟩
      by_cases hReq : R = R₀
      · subst hReq
        convert ht₀ using 1
        ext i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi]
      · have har0 : σ.arity R = 0 := by
          have hpair : σ.arity R + σ.arity R₀ ≤ totalArity σ := by
            have hsub : ({R, R₀} : Finset σ.Sym) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset (f := σ.arity) hsub
            rw [Finset.sum_pair hReq] at hle
            exact hle
          omega
        rcases hTne R with ⟨t, ht⟩
        convert ht using 1
        ext i
        exact Fin.elim0 (har0 ▸ i)

/-- **Theorem 3 (bounded-width specialization, `the:main`, `main.tex:1034–1035`)**: In particular,
if `(S, T)` has bounded width and `U ∘ V = S²` for all `U, V ∈ 𝒢(S)`, then `T` is reflexive. -/
theorem reflexive_of_boundedWidth {σ : RelSignature} {D₁ D₂ : Type*}
    [Finite D₁] [Nonempty D₁] [Finite D₂]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hST : HasHom S T)
    (hr : 2 ≤ totalArity σ ∨ ∀ R : σ.Sym, (T.rel R).Nonempty)
    (hb : HasBoundedWidth S T)
    (hA1 : ∀ U ∈ structBinaryProjs S, ∀ V ∈ structBinaryProjs S, relComp U V = Set.univ) :
    T.IsReflexive :=
  reflexive_of_sublinearWidth hST hr hb.hasSublinearWidth hA1

/-! ### Assumption A1 for `exactlyStruct s r` (`r ≥ 3`, `0 < s < r`) and Corollary 2 (`cor:wnus`) -/

/-- For `r ≥ 3` and `0 < s < r`, the Boolean structure `s-IN-r-SAT` satisfies Assumption A1:
`U ∘ V = Bool × Bool` for all binary projections `U, V ∈ 𝒢(s-IN-r-SAT)`. -/
theorem exactlyStruct_satisfies_A1 {s r : ℕ} (hs : 0 < s) (hsr : s < r) (hr3 : 3 ≤ r) :
    ∀ U ∈ binaryProjs ((exactlyStruct s r).rel ()),
      ∀ V ∈ binaryProjs ((exactlyStruct s r).rel ()), relComp U V = Set.univ := by
  classical
  -- Helper: given distinct coordinates `i ≠ j` and target values `a, b : Bool`, build a tuple in
  -- `s-IN-r-SAT` with `t i = a` and `t j = b` whenever the remaining `r - 2` coordinates can hold
  -- the remaining `true` count.
  have hbuild : ∀ (i j : Fin r) (hij : i ≠ j) (a b : Bool),
      (if a then 1 else 0) + (if b then 1 else 0) ≤ s →
      s - ((if a then 1 else 0) + (if b then 1 else 0)) ≤ r - 2 →
      (a, b) ∈ binaryProj ((exactlyStruct s r).rel ()) i j := by
    intro i j hij a b hlo hhi
    let rest : Finset (Fin r) := (Finset.univ.erase i).erase j
    have hrest_card : rest.card = r - 2 := by
      have hj_in : j ∈ (Finset.univ : Finset (Fin r)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hAsub, hAcard⟩ :=
      Finset.exists_subset_card_eq (hrest_card.symm ▸ hhi : s - _ ≤ rest.card)
    let t : Fin r → Bool := fun k ↦ if k = i then a else if k = j then b else decide (k ∈ A)
    have hiNotA : i ∉ A := fun h ↦ by
      have := hAsub h
      simp [rest] at this
    have hjNotA : j ∉ A := fun h ↦ by
      have := hAsub h
      simp [rest] at this
    have hfilt : (Finset.univ.filter fun k : Fin r ↦ t k = true) =
        (if a then {i} else ∅) ∪ (if b then {j} else ∅) ∪ A := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, t]
      by_cases hki : k = i
      · subst hki
        cases a <;> cases b <;> simp [hij, hiNotA]
      · by_cases hkj : k = j
        · subst hkj
          cases a <;> cases b <;> simp [hki, hjNotA]
        · cases a <;> cases b <;> simp [hki, hkj]
    have hcard_t : (Finset.univ.filter fun k : Fin r ↦ t k = true).card = s := by
      rw [hfilt]
      have hdisj1 : Disjoint (if a then ({i} : Finset (Fin r)) else ∅)
          (if b then ({j} : Finset (Fin r)) else ∅) := by
        cases a <;> cases b <;> simp [hij]
      have hdisj2 : Disjoint ((if a then ({i} : Finset (Fin r)) else ∅) ∪
          (if b then ({j} : Finset (Fin r)) else ∅)) A := by
        rw [Finset.disjoint_left]
        intro k hk hkA
        rcases Finset.mem_union.mp hk with h1 | h2
        · cases a
          · simp at h1
          · simp only [↓reduceIte, Finset.mem_singleton] at h1
            exact hiNotA (h1 ▸ hkA)
        · cases b
          · simp at h2
          · simp only [↓reduceIte, Finset.mem_singleton] at h2
            exact hjNotA (h2 ▸ hkA)
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hAcard]
      cases a <;> cases b <;> simp at hlo hhi ⊢ <;> omega
    refine ⟨t, hcard_t, ?_, ?_⟩
    · simp [t]
    · simp [t, hij.symm]
  rintro U ⟨i₁, j₁, h1, rfl⟩ V ⟨i₂, j₂, h2, rfl⟩
  ext ⟨a, b⟩
  simp only [mem_relComp, Set.mem_univ, iff_true]
  by_cases hsle : s ≤ r - 2
  · -- Pick witness `c = false`.
    refine ⟨false, hbuild i₁ j₁ h1 a false (by cases a <;> simp; omega)
        (by cases a <;> simp <;> omega),
      hbuild i₂ j₂ h2 false b (by cases b <;> simp; omega)
        (by cases b <;> simp <;> omega)⟩
  · -- Here `s = r - 1 ≥ 2`; pick witness `c = true`.
    refine ⟨true, hbuild i₁ j₁ h1 a true (by cases a <;> simp <;> omega)
        (by cases a <;> simp <;> omega),
      hbuild i₂ j₂ h2 true b (by cases b <;> simp <;> omega)
        (by cases b <;> simp <;> omega)⟩

/-- **Corollary 2 (`cor:wnus`, `main.tex:1068–1089`)**: Let `(S, T)` be a finite nonempty PCSP
template of sublinear width. Then `Pol(S, T)` contains a WNU polymorphism of arity `m` for every
integer `m ≥ 3`. -/
theorem exists_wnu_of_sublinearWidth {σ : RelSignature} {D₁ D₂ : Type*}
    [Finite D₁] [Finite D₂]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hST : HasHom S T) (hsub : HasSublinearWidth S T)
    {m : ℕ} (hm : 3 ≤ m) :
    ∃ f : (Fin m → D₁) → D₂, IsPCSPPolymorphism S T f ∧ IsWNU f := by
  classical
  let _ := Fintype.ofFinite D₁
  let _ := Fintype.ofFinite D₂
  let M := polMinion S T hST
  let S' := wnuTestStruct m
  let T' := freeStructure S' M
  have hST' : HasHom S' T' := hom_to_freeStructure S' M
  obtain ⟨ξ⟩ := exists_minionHom_to_pol_freeStructure S' M
  -- Show `T'` is reflexive, then apply Example 1 (`wnu_iff_freeStructure_reflexive`).
  have hrefl : T'.IsReflexive := by
    by_contra hnot
    have hA1 : ∀ U ∈ binaryProjs (S'.rel ()), ∀ V ∈ binaryProjs (S'.rel ()),
        relComp U V = Set.univ :=
      exactlyStruct_satisfies_A1 (s := 1) (r := m) Nat.one_pos (by omega) hm
    have hq : 2 ≤ Fintype.card (M.ops (Fintype.card Bool) Fintype.card_pos) := by
      rcases hST' with ⟨f⟩
      have _ : Nonempty (M.ops (Fintype.card Bool) Fintype.card_pos) := ⟨f false⟩
      have hpos : 1 ≤ Fintype.card (M.ops (Fintype.card Bool) Fintype.card_pos) := Fintype.card_pos
      by_contra hlt
      have hsubsing : Subsingleton (M.ops (Fintype.card Bool) Fintype.card_pos) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      apply hnot
      refine ⟨f false, fun ⟨⟩ ↦ ?_⟩
      have ht := f.map_rel () (oneHotTuple m ⟨0, by omega⟩)
        (oneHotTuple_mem_wnuTestStruct ⟨0, by omega⟩)
      convert ht using 1
    obtain ⟨C, hC⟩ :=
      exists_consistent_nonhomomorphic_linearEdges S' T' (by omega) hq hA1 hnot
    obtain ⟨k₂, hk₂o, hk₂w⟩ := hasLinearDensitySublinearWidth_of_minionHom hST hST' ξ hsub C
    obtain ⟨n, I, _, hedges, hcons, hnoHom⟩ := hC k₂ hk₂o 0
    have hdens : (∑ R : (singleRelSig m).Sym, Nat.card (I.rel R)) ≤ C * n := by
      simpa using hedges
    exact hnoHom (hk₂w n I hdens hcons)
  obtain ⟨g, hwnu⟩ := (wnu_iff_freeStructure_reflexive (by omega : 0 < m) M).mp hrefl
  exact ⟨g.1, g.2, hwnu⟩

/-- **Corollary 2 (bounded-width specialization, `cor:wnus`, `main.tex:1068–1072`)**: Every finite
PCSP template `(S, T)` of bounded width admits an `m`-ary WNU polymorphism for all `m ≥ 3`. -/
theorem exists_wnu_of_boundedWidth {σ : RelSignature} {D₁ D₂ : Type*}
    [Finite D₁] [Finite D₂]
    {S : RelStructure σ D₁} {T : RelStructure σ D₂}
    (hST : HasHom S T) (hb : HasBoundedWidth S T)
    {m : ℕ} (hm : 3 ≤ m) :
    ∃ f : (Fin m → D₁) → D₂, IsPCSPPolymorphism S T f ∧ IsWNU f :=
  exists_wnu_of_sublinearWidth hST hb.hasSublinearWidth hm

/-! ### Unlabeled Lemma (`main.tex:1101–1130`): `(2-IN-4, 4-NAE)` WNUs vs. Sublinear Width -/

/-- Majority-with-first-tiebreak `m`-ary Boolean operation from `main.tex:1116–1121`. -/
def majorityTieFirst (m : ℕ) (hm : 0 < m) (x : Fin m → Bool) : Bool :=
  if m < 2 * (Finset.univ.filter fun i : Fin m ↦ x i = true).card then true
  else if m < 2 * (Finset.univ.filter fun i : Fin m ↦ x i = false).card then false
  else x ⟨0, hm⟩

/-- **Unlabeled Lemma (`main.tex:1101–1130`)**: The PCSP template `(2-IN-4, 4-NAE)` does not have
sublinear (or bounded) width, yet its polymorphism minion contains a WNU of every arity `m ≥ 3`. -/
theorem exactlyTwoFour_naeFour_wnu_not_sublinearWidth :
    HasHom (exactlyStruct 2 4) (naeStruct 4) ∧
    ¬ HasSublinearWidth (exactlyStruct 2 4) (naeStruct 4) ∧
    ¬ HasBoundedWidth (exactlyStruct 2 4) (naeStruct 4) ∧
    ∀ m : ℕ, 3 ≤ m →
      ∃ f : (Fin m → Bool) → Bool,
        IsPCSPPolymorphism (exactlyStruct 2 4) (naeStruct 4) f ∧ IsWNU f := by
  have hhom : HasHom (exactlyStruct 2 4) (naeStruct 4) :=
    exactly_hasHom_nae (by norm_num) (by norm_num)
  have hnoSub : ¬ HasSublinearWidth (exactlyStruct 2 4) (naeStruct 4) := by
    intro hsub
    have hA1 : ∀ U ∈ structBinaryProjs (exactlyStruct 2 4),
        ∀ V ∈ structBinaryProjs (exactlyStruct 2 4), relComp U V = Set.univ := by
      rw [structBinaryProjs_singleRel]
      exact exactlyStruct_satisfies_A1 (by norm_num) (by norm_num) (by norm_num)
    exact not_isReflexive_nae 4 (reflexive_of_sublinearWidth_arity_ge_two hhom
      (by rw [totalArity_singleRelSig]; omega) hsub hA1)
  refine ⟨hhom, hnoSub, fun hb ↦ hnoSub hb.hasSublinearWidth, fun m hm ↦ ?_⟩
  have hm0 : 0 < m := by omega
  refine ⟨majorityTieFirst m hm0, ?_, ?_⟩
  · -- Double-counting proof that `majorityTieFirst m hm0` is a polymorphism `(2-IN-4, 4-NAE)`.
    intro ⟨⟩ a ha
    rw [mem_naeStruct_rel]
    let ct (k : Fin 4) : ℕ := (Finset.univ.filter fun j : Fin m ↦ a j k = true).card
    let cf (k : Fin 4) : ℕ := (Finset.univ.filter fun j : Fin m ↦ a j k = false).card
    have hct_cf : ∀ k : Fin 4, ct k + cf k = m := fun k ↦ by
      have hcompl : (Finset.univ.filter fun j : Fin m ↦ a j k = false) =
          (Finset.univ.filter fun j : Fin m ↦ ¬ a j k = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases a j k <;> simp
      dsimp only [ct, cf]
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hsum_ct : ∑ k : Fin 4, ct k = 2 * m := by
      calc
        ∑ k : Fin 4, ct k
            = ∑ k : Fin 4, ∑ j : Fin m, if a j k = true then 1 else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ by
                dsimp only [ct]; rw [Finset.card_filter]
        _ = ∑ j : Fin m, ∑ k : Fin 4, if a j k = true then 1 else 0 := Finset.sum_comm
        _ = ∑ j : Fin m, 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.card_filter]
                exact ha j
        _ = 2 * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_comm]
    by_cases hall : ∀ k : Fin 4, 2 * ct k = m
    · -- Every column is tied, so `majorityTieFirst` returns the first row `a 0`.
      have hrow0 : ∀ k : Fin 4, majorityTieFirst m hm0 (fun j ↦ a j k) = a ⟨0, hm0⟩ k := by
        intro k
        dsimp only [majorityTieFirst]
        have h1 : ¬ m < 2 * ct k := by have := hall k; omega
        have h2 : ¬ m < 2 * cf k := by have := hall k; have := hct_cf k; omega
        change (if m < 2 * ct k then true else if m < 2 * cf k then false else a ⟨0, hm0⟩ k) = _
        simp only [h1, h2, ite_false]
      simp_rw [hrow0]
      have hnae0 : a ⟨0, hm0⟩ ∈ (naeStruct 4).rel () := by
        have hmem := ha ⟨0, hm0⟩
        rw [mem_exactlyStruct_rel] at hmem
        constructor
        · by_contra hno
          push Not at hno
          have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ a ⟨0, hm0⟩ i = true) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases hi : a ⟨0, hm0⟩ i
            · exact False.elim (hno i hi)
            · rfl
          rw [hfilt, Finset.card_univ, Fintype.card_fin] at hmem
          omega
        · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
            0 < (Finset.univ.filter fun i : Fin 4 ↦ a ⟨0, hm0⟩ i = true).card)
          exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      exact hnae0
    · -- Not all columns are tied; since `∑ 2 * ct k = 4 * m`, one exceeds `m` and one is `< m`.
      push Not at hall
      rcases hall with ⟨k₀, hk₀⟩
      have hex_gt : ∃ k : Fin 4, m < 2 * ct k := by
        by_contra hno
        push Not at hno
        have hlt_k₀ : 2 * ct k₀ < m := by have := hno k₀; omega
        have hsum_lt : ∑ k : Fin 4, 2 * ct k < ∑ _k : Fin 4, m :=
          Finset.sum_lt_sum (fun k _ ↦ hno k) ⟨k₀, Finset.mem_univ _, hlt_k₀⟩
        rw [← Finset.mul_sum, hsum_ct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hsum_lt
        omega
      have hex_lt : ∃ k : Fin 4, 2 * ct k < m := by
        by_contra hno
        push Not at hno
        have hgt_k₀ : m < 2 * ct k₀ := by have := hno k₀; omega
        have hsum_gt : ∑ _k : Fin 4, m < ∑ k : Fin 4, 2 * ct k :=
          Finset.sum_lt_sum (fun k _ ↦ hno k) ⟨k₀, Finset.mem_univ _, hgt_k₀⟩
        rw [← Finset.mul_sum, hsum_ct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hsum_gt
        omega
      rcases hex_lt with ⟨kf, hkf⟩
      rcases hex_gt with ⟨kt, hkt⟩
      refine ⟨⟨kf, ?_⟩, ⟨kt, ?_⟩⟩
      · dsimp only [majorityTieFirst]
        have h1 : ¬ m < 2 * ct kf := by omega
        have h2 : m < 2 * cf kf := by have := hct_cf kf; omega
        change (if m < 2 * ct kf then true else if m < 2 * cf kf then false else _) = false
        simp only [h1, h2, ite_false, ite_true]
      · dsimp only [majorityTieFirst]
        change (if m < 2 * ct kt then true else _) = true
        simp only [hkt, ite_true]
  · -- WNU check for `m ≥ 3`: `majorityTieFirst` returns `x` on `Function.update (fun _ ↦ x) i y`.
    intro x y i j
    have heval : ∀ k : Fin m,
        majorityTieFirst m hm0 (Function.update (fun _ ↦ x) k y) = x := fun k ↦ by
      have hge : m - 1 ≤ (Finset.univ.filter fun l : Fin m ↦
          Function.update (fun _ ↦ x) k y l = x).card := by
        have hsub : (Finset.univ.erase k) ⊆
            Finset.univ.filter fun l : Fin m ↦ Function.update (fun _ ↦ x) k y l = x := by
          intro l hl
          have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, by simp [Function.update_of_ne hlk]⟩
        calc
          m - 1 = (Finset.univ.erase k).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := Finset.card_le_card hsub
      dsimp only [majorityTieFirst]
      cases x
      · -- `x = false`: at least `m - 1` occurrences of `false`, so `≤ 1` of `true`.
        have hcompl : (Finset.univ.filter fun l : Fin m ↦
            Function.update (fun _ ↦ false) k y l = true).card +
            (Finset.univ.filter fun l : Fin m ↦
            Function.update (fun _ ↦ false) k y l = false).card = m := by
          have heq : (Finset.univ.filter fun l : Fin m ↦
              Function.update (fun _ ↦ false) k y l = false) =
              (Finset.univ.filter fun l : Fin m ↦
              ¬ Function.update (fun _ ↦ false) k y l = true) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases Function.update (fun _ ↦ false) k y l <;> simp
          rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        have hnot1 : ¬ m < 2 * (Finset.univ.filter fun l : Fin m ↦
            Function.update (fun _ ↦ false) k y l = true).card := by omega
        have hpos2 : m < 2 * (Finset.univ.filter fun l : Fin m ↦
            Function.update (fun _ ↦ false) k y l = false).card := by omega
        simp only [hnot1, hpos2, ite_false, ite_true]
      · -- `x = true`: at least `m - 1` occurrences of `true`, so `2 * card > m`.
        have hpos1 : m < 2 * (Finset.univ.filter fun l : Fin m ↦
            Function.update (fun _ ↦ true) k y l = true).card := by omega
        simp only [hpos1, ite_true]
    rw [heval i, heval j]

/-! ### Lemma 2 (`le:ExNAE`) and Corollary 3 (`cor:separation`): SA-Width 2 Separation -/

/-- The alternating threshold operation of arity `m` from `main.tex:1149–1151`: outputs `true` iff
`∑_{i=0}^{m-1} (-1)^i · (if x i then 1 else 0) > 0`. -/
def alternatingThreshold (m : ℕ) (x : Fin m → Bool) : Bool :=
  decide ((0 : ℤ) < ∑ i : Fin m, if i.1 % 2 = 0 then (if x i then 1 else 0)
    else -(if x i then 1 else 0))

/-- First half of **Lemma 2 (`le:ExNAE`, `main.tex:1148–1169`)**: For `0 < s < r` and every odd
`m ≥ 3`, the alternating threshold operation of arity `m` is a polymorphism of
`(s-IN-r-SAT, r-NAE-SAT)`. -/
theorem alternatingThreshold_isPolymorphism {s r m : ℕ}
    (hs : 0 < s) (hsr : s < r) (hm_odd : m % 2 = 1) :
    IsPCSPPolymorphism (exactlyStruct s r) (naeStruct r) (alternatingThreshold m) := by
  intro ⟨⟩ a ha
  rw [mem_naeStruct_rel]
  let score (k : Fin r) : ℤ :=
    ∑ i : Fin m, if i.1 % 2 = 0 then (if a i k then 1 else 0) else -(if a i k then 1 else 0)
  have hsum : ∑ k : Fin r, score k = (s : ℤ) := by
    have hrow : ∀ i : Fin m, (∑ k : Fin r, if a i k = true then (1 : ℤ) else 0) = (s : ℤ) := by
      intro i
      have hcard : (Finset.univ.filter fun k : Fin r ↦ a i k = true).card = s := ha i
      calc
        (∑ k : Fin r, if a i k = true then (1 : ℤ) else 0)
            = ((Finset.univ.filter fun k : Fin r ↦ a i k = true).card : ℤ) := by
              simp [Finset.sum_boole]
        _ = (s : ℤ) := by exact_mod_cast hcard
    have hsum_sign : (∑ i : Fin m, if i.1 % 2 = 0 then (1 : ℤ) else -1) = 1 := by
      have hnat : ∀ t : ℕ, (∑ i : Fin (2 * t + 1), if i.1 % 2 = 0 then (1 : ℤ) else -1) = 1 := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
            Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih]
          have h1 : (2 * t + 1) % 2 = 1 := by omega
          have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
          simp [h1, h2]
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have h := hnat (m / 2)
      exact hm_eq ▸ h
    calc
      ∑ k : Fin r, score k
          = ∑ i : Fin m, ∑ k : Fin r,
              if i.1 % 2 = 0 then (if a i k then (1 : ℤ) else 0)
              else -(if a i k then (1 : ℤ) else 0) := Finset.sum_comm
      _ = ∑ i : Fin m, (if i.1 % 2 = 0 then (1 : ℤ) else -1) * (s : ℤ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hpar
            · rw [one_mul]; exact hrow i
            · rw [neg_one_mul, Finset.sum_neg_distrib, hrow i]
      _ = (∑ i : Fin m, if i.1 % 2 = 0 then (1 : ℤ) else -1) * (s : ℤ) := by
            rw [← Finset.sum_mul]
      _ = (s : ℤ) := by rw [hsum_sign, one_mul]
  -- Since `0 < ∑ score k = s < r`, some coordinate has `score k > 0` and some has `score k ≤ 0`.
  have hex_pos : ∃ j : Fin r, 0 < score j := by
    by_contra hno
    push Not at hno
    have hle : ∑ k : Fin r, score k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hno k
    omega
  have hex_nonpos : ∃ i : Fin r, score i ≤ 0 := by
    by_contra hno
    push Not at hno
    have hge : (r : ℤ) ≤ ∑ k : Fin r, score k := by
      calc
        (r : ℤ) = ∑ _k : Fin r, (1 : ℤ) := by simp
        _ ≤ ∑ k : Fin r, score k := Finset.sum_le_sum fun k _ ↦ by have := hno k; omega
    omega
  rcases hex_nonpos with ⟨i, hi⟩
  rcases hex_pos with ⟨j, hj⟩
  refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · change decide (0 < score i) = false
    simp [not_lt.mpr hi]
  · change decide (0 < score j) = true
    simp [hj]

/-- **Lemma 2 (`le:ExNAE`, `main.tex:1143–1191`)**: For all integers `0 < s < r`, the PCSP
template `(s-IN-r-SAT, r-NAE-SAT)` has Sherali-Adams width `2`. -/
theorem exactly_nae_hasSAWidth_two {s r : ℕ} (hs : 0 < s) (hsr : s < r) :
    HasSAWidth (exactlyStruct s r) (naeStruct r) (fun _ ↦ 2) := by
  intro n I ⟨x', hx'⟩
  have hrpos : 0 < r := by omega
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  let θ : ℝ := (s : ℝ) / (r : ℝ)
  have hθ0 : 0 < θ := div_pos (by exact_mod_cast hs) hrR
  have hθ1 : θ < 1 := (div_lt_one hrR).mpr (by exact_mod_cast hsr)
  -- Step 1: Condition `x'` on each variable `v : Fin n` to obtain an augmented `SA¹` solution
  -- `y v : Fin n → ℝ` with `y v v ∈ {0, 1}` and `∑ i, y v (u i) = s` for every `u ∈ I.rel ()`.
  let sing (u : Fin n) (a : Bool) : Fin n → Option Bool :=
    Function.update (fun _ ↦ none) u (some a)
  have hsing_card : ∀ (u : Fin n) (a : Bool), (partialDom (sing u a)).card = 1 := fun u a ↦ by
    have hdom : partialDom (sing u a) = {u} := by
      ext w
      simp only [mem_partialDom, Finset.mem_singleton, sing]
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [hwu]
    rw [hdom, Finset.card_singleton]
  have haug : ∀ v : Fin n, ∃ y : Fin n → ℝ,
      (y v = 0 ∨ y v = 1) ∧
      ∀ u ∈ I.rel (), ∑ i : Fin r, y (u i) = (s : ℝ) := by
    intro v
    have hsum_v : x' (sing v false) + x' (sing v true) = 1 := by
      have hm := hx'.marginal (fun _ ↦ none) (by simp) v rfl
      rw [hx'.empty_eq_one, Fintype.sum_bool, add_comm] at hm
      exact hm
    have hpos_b : ∃ b : Bool, 0 < x' (sing v b) := by
      by_contra hno
      push Not at hno
      have hf := hno false
      have ht := hno true
      linarith
    rcases hpos_b with ⟨b, hdb⟩
    let d : ℝ := x' (sing v b)
    refine ⟨fun u ↦ saExtVal x' (sing v b) u true / d, ?_, ?_⟩
    · cases b
      · left
        dsimp only
        have hval : saExtVal x' (sing v false) v true = 0 := by
          rw [saExtVal_of_some x' (show sing v false v = some false by simp [sing])]
          simp
        rw [hval, zero_div]
      · right
        dsimp only
        have hval : saExtVal x' (sing v true) v true = d := by
          rw [saExtVal_of_some x' (show sing v true v = some true by simp [sing])]
          simp [d]
        rw [hval, div_self hdb.ne']
    · intro u hu
      obtain ⟨w, _, hwS, hwsum, hwy⟩ :=
        hx'.polytope (sing v b) (by rw [hsing_card]; change 1 < 2; omega) () u hu
      have hsum_eq : ∑ i : Fin r, saExtVal x' (sing v b) (u i) true = (s : ℝ) * d := by
        calc
          ∑ i : Fin r, saExtVal x' (sing v b) (u i) true
              = ∑ i : Fin r, ∑ t : Fin r → Bool, if t i = true then w t else 0 :=
                Finset.sum_congr rfl fun i _ ↦ hwy i true
          _ = ∑ t : Fin r → Bool, ∑ i : Fin r, if t i = true then w t else 0 := Finset.sum_comm
          _ = ∑ t : Fin r → Bool,
                ((Finset.univ.filter fun i : Fin r ↦ t i = true).card : ℝ) * w t := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ t : Fin r → Bool, (s : ℝ) * w t := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                by_cases htS : t ∈ (exactlyStruct s r).rel ()
                · rw [mem_exactlyStruct_rel] at htS
                  rw [htS]
                · rw [hwS t htS, mul_zero, mul_zero]
          _ = (s : ℝ) * ∑ t : Fin r → Bool, w t := by rw [← Finset.mul_sum]
          _ = (s : ℝ) * d := by rw [hwsum]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum_eq, mul_inv_cancel_right₀ hdb.ne']
  choose y hy_diag hy_sum using haug
  -- Step 2: Lexicographic rounding around threshold `θ = s / r ∈ (0, 1)`.
  have hne_set : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ y v u ≠ θ).Nonempty := fun u ↦ by
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    rcases hy_diag u with h0 | h1 <;> linarith
  let firstIdx (u : Fin n) : Fin n :=
    (Finset.univ.filter fun v : Fin n ↦ y v u ≠ θ).min' (hne_set u)
  have hfirst_ne : ∀ u : Fin n, y (firstIdx u) u ≠ θ := fun u ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne_set u))).2
  have hfirst_min : ∀ (u v : Fin n), y v u ≠ θ → firstIdx u ≤ v := fun u v hv ↦
    Finset.min'_le _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  let h : Fin n → Bool := fun u ↦ decide (θ < y (firstIdx u) u)
  refine ⟨⟨h, fun ⟨⟩ u hu ↦ ?_⟩⟩
  rw [mem_naeStruct_rel]
  let idxSet : Finset (Fin n) := Finset.univ.image fun i : Fin r ↦ firstIdx (u i)
  have hidx_ne : idxSet.Nonempty := ⟨firstIdx (u ⟨0, hrpos⟩), Finset.mem_image.mpr
    ⟨⟨0, hrpos⟩, Finset.mem_univ _, rfl⟩⟩
  let v₀ : Fin n := idxSet.min' hidx_ne
  have hv₀_le : ∀ i : Fin r, v₀ ≤ firstIdx (u i) := fun i ↦
    Finset.min'_le idxSet (firstIdx (u i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem idxSet hidx_ne)
  have hsum_zero : ∑ i : Fin r, (y v₀ (u i) - θ) = 0 := by
    rw [Finset.sum_sub_distrib, hy_sum v₀ u hu, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [θ]
    field_simp [hrR.ne']
    ring
  have hi₀_ne : y v₀ (u i₀) - θ ≠ 0 := by
    dsimp only [v₀]
    rw [← hi₀]
    exact sub_ne_zero.mpr (hfirst_ne (u i₀))
  have hex_lt : ∃ i : Fin r, y v₀ (u i) < θ := by
    by_contra hno
    push Not at hno
    have hgt : 0 < y v₀ (u i₀) - θ := lt_of_le_of_ne (sub_nonneg.mpr (hno i₀)) hi₀_ne.symm
    have hsum_pos : 0 < ∑ i : Fin r, (y v₀ (u i) - θ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (y v₀ (u i) - θ) :=
        Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hno i)
      linarith
    linarith
  have hex_gt : ∃ j : Fin r, θ < y v₀ (u j) := by
    by_contra hno
    push Not at hno
    have hlt : y v₀ (u i₀) - θ < 0 := lt_of_le_of_ne (sub_nonpos.mpr (hno i₀)) hi₀_ne
    have hsum_neg : ∑ i : Fin r, (y v₀ (u i) - θ) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (y v₀ (u i) - θ) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (hno i)
      linarith
    linarith
  rcases hex_lt with ⟨i, hi⟩
  rcases hex_gt with ⟨j, hj⟩
  have hfi : firstIdx (u i) = v₀ := le_antisymm (hfirst_min (u i) v₀ (ne_of_lt hi)) (hv₀_le i)
  have hfj : firstIdx (u j) = v₀ := le_antisymm (hfirst_min (u j) v₀ (ne_of_gt hj)) (hv₀_le j)
  refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · change decide (θ < y (firstIdx (u i)) (u i)) = false
    rw [hfi]
    simp [not_lt.mpr hi.le]
  · change decide (θ < y (firstIdx (u j)) (u j)) = true
    rw [hfj]
    simp [hj]

/-- **Corollary 3 (`cor:separation`, `main.tex:1195–1202`)**: For any integers `0 < s < r` with
`r > 2`, the PCSP template `(s-IN-r-SAT, r-NAE-SAT)` has Sherali-Adams width `2` (and hence bounded
SA-width), yet does not have sublinear (or bounded) width. -/
theorem separation_saWidth_vs_sublinearWidth {s r : ℕ}
    (hs : 0 < s) (hsr : s < r) (hr3 : 3 ≤ r) :
    HasHom (exactlyStruct s r) (naeStruct r) ∧
    HasSAWidth (exactlyStruct s r) (naeStruct r) (fun _ ↦ 2) ∧
    HasBoundedSAWidth (exactlyStruct s r) (naeStruct r) ∧
    ¬ HasSublinearWidth (exactlyStruct s r) (naeStruct r) ∧
    ¬ HasBoundedWidth (exactlyStruct s r) (naeStruct r) := by
  have hhom : HasHom (exactlyStruct s r) (naeStruct r) := exactly_hasHom_nae hs hsr
  have hsa2 : HasSAWidth (exactlyStruct s r) (naeStruct r) (fun _ ↦ 2) :=
    exactly_nae_hasSAWidth_two hs hsr
  have hnoSub : ¬ HasSublinearWidth (exactlyStruct s r) (naeStruct r) := by
    intro hsub
    have hA1 : ∀ U ∈ structBinaryProjs (exactlyStruct s r),
        ∀ V ∈ structBinaryProjs (exactlyStruct s r), relComp U V = Set.univ := by
      rw [structBinaryProjs_singleRel]
      exact exactlyStruct_satisfies_A1 hs hsr hr3
    have htot : 2 ≤ totalArity (singleRelSig r) := by rw [totalArity_singleRelSig]; omega
    exact not_isReflexive_nae r (reflexive_of_sublinearWidth_arity_ge_two hhom htot hsub hA1)
  exact ⟨hhom, hsa2, ⟨2, hsa2⟩, hnoSub, fun hb ↦ hnoSub hb.hasSublinearWidth⟩

end Papers.arxiv_2107_05886
