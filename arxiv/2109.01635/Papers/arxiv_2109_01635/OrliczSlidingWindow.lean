module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.OrliczAlgorithm
public import Papers.arxiv_2109_01635.OrliczCoreset
public import Papers.arxiv_2109_01635.OrliczDefs
public import Papers.arxiv_2109_01635.OrliczNet
public import Papers.arxiv_2109_01635.OrliczSensitivities
public import Papers.arxiv_2109_01635.OrliczSubspace
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliding-Window Orlicz Subspace Embeddings (`thm:orlicz:se:sw`, Intro Orlicz Theorem)

Formalizes **Theorem `thm:orlicz:se:sw`** (`main.tex:571-575`, sliding-window `(1 + ε)` Orlicz
subspace embedding storing `O((d² Δ / ε²) log⁵ n log κ)` weighted rows via randomized Bentley–Saxe
merge-and-reduce) and the summary **Intro Orlicz Theorem** (`main.tex:337-341`) of
Braverman–Wei–Zhou (`arXiv:2109.01635`).

## Main definitions

- `Papers.arxiv_2109_01635.swOrliczCarryPMF`, `swOrliczPMF`: randomized (`PMF.bind`)
  Bentley–Saxe sliding-window Orlicz merge-and-reduce distribution.

## Main results

- `Papers.arxiv_2109_01635.toOuterMeasure_bind_bad_le`: `PMF.bind` bad-event union bound.
- `Papers.arxiv_2109_01635.thm_orlicz_se_sw`: **Theorem `thm:orlicz:se:sw`** (`main.tex:571-575`).
- `Papers.arxiv_2109_01635.thm_orlicz_intro`: combined streaming and sliding-window Orlicz
  subspace embedding theorem (`main.tex:337-341`).
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Probability Finset
open scoped BigOperators ENNReal Matrix

/-! ### Randomized Sliding-Window Orlicz Subspace Embedding (`thm:orlicz:se:sw`) -/

/-- `PMF.bind` bad-event union bound in `ℝ`: if `p` fails `P₁` with probability `≤ δ₁` and every
state satisfying `P₁` transitions via `f` to fail `P₂` with probability `≤ δ₂`, then `p.bind f`
fails `P₂` with probability `≤ δ₁ + δ₂`. -/
theorem toOuterMeasure_bind_bad_le {α β : Type*} (p : PMF α) (f : α → PMF β)
    (P₁ : α → Prop) (P₂ : β → Prop) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hp : (p.toOuterMeasure {a | ¬P₁ a}).toReal ≤ δ₁)
    (hf : ∀ a, P₁ a → ((f a).toOuterMeasure {b | ¬P₂ b}).toReal ≤ δ₂) :
    ((p.bind f).toOuterMeasure {b | ¬P₂ b}).toReal ≤ δ₁ + δ₂ := by
  classical
  have htsum : (p.bind f).toOuterMeasure {b | ¬P₂ b} =
      ∑' a : α, p a * (f a).toOuterMeasure {b | ¬P₂ b} := by
    simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq, PMF.bind_apply]
    have h1 : ∀ b : β, (if ¬P₂ b then ∑' a : α, p a * f a b else 0) =
        ∑' a : α, p a * (if ¬P₂ b then f a b else 0) := fun b ↦ by
      split_ifs <;> simp
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun a ↦ ?_
    rw [← ENNReal.tsum_mul_left]
  have hle_enn : (p.bind f).toOuterMeasure {b | ¬P₂ b} ≤
      p.toOuterMeasure {a | ¬P₁ a} + ENNReal.ofReal δ₂ := by
    rw [htsum]
    have hsplit : ∑' a : α, p a * (f a).toOuterMeasure {b | ¬P₂ b} ≤
        ∑' a : α, (if ¬P₁ a then p a else p a * ENNReal.ofReal δ₂) := by
      refine tsum_le_tsum fun a ↦ ?_
      by_cases ha : P₁ a
      · simp only [ha, not_true_eq_false, ↓reduceIte]
        have hfa : (f a).toOuterMeasure {b | ¬P₂ b} ≤ ENNReal.ofReal δ₂ := by
          rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top (f a) _)]
          exact ENNReal.ofReal_le_ofReal (hf a ha)
        gcongr
      · simp only [ha, not_false_eq_true, ↓reduceIte]
        have hle1 : (f a).toOuterMeasure {b | ¬P₂ b} ≤ 1 := by
          calc (f a).toOuterMeasure {b | ¬P₂ b}
              ≤ (f a).toOuterMeasure Set.univ := (f a).toOuterMeasure.mono (Set.subset_univ _)
            _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
        calc p a * (f a).toOuterMeasure {b | ¬P₂ b}
            ≤ p a * 1 := by gcongr
          _ = p a := mul_one _
    have hsum_bound : ∑' a : α, (if ¬P₁ a then p a else p a * ENNReal.ofReal δ₂) ≤
        p.toOuterMeasure {a | ¬P₁ a} + ENNReal.ofReal δ₂ := by
      have hterm : ∀ a : α, (if ¬P₁ a then p a else p a * ENNReal.ofReal δ₂) ≤
          (if ¬P₁ a then p a else 0) + p a * ENNReal.ofReal δ₂ := fun a ↦ by
        split_ifs <;> simp
      calc ∑' a : α, (if ¬P₁ a then p a else p a * ENNReal.ofReal δ₂)
          ≤ ∑' a : α, ((if ¬P₁ a then p a else 0) + p a * ENNReal.ofReal δ₂) :=
            tsum_le_tsum hterm
        _ = (∑' a : α, if ¬P₁ a then p a else 0) + ∑' a : α, p a * ENNReal.ofReal δ₂ :=
            tsum_add
        _ = p.toOuterMeasure {a | ¬P₁ a} + ENNReal.ofReal δ₂ := by
            rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
            congr 1
            simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    exact hsplit.trans hsum_bound
  have htop : p.toOuterMeasure {a | ¬P₁ a} + ENNReal.ofReal δ₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top p _, ENNReal.ofReal_ne_top⟩
  have hr := (ENNReal.toReal_mono htop hle_enn).trans_eq
    (by rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top p _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ₂])
  linarith

/-- Randomized binary carry-insert step using repaired weighted Algorithm 1
(`weightedOrliczProcess`) at every dyadic block merge. -/
noncomputable def swOrliczCarryPMF {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (Δ α : ℝ) :
    SWBlock n → List (SWBlock n) → PMF (List (SWBlock n))
  | b_new, [] => PMF.pure [b_new]
  | b_new, b_old :: rest =>
    if heq : b_new.level = b_old.level then
      if hstart : b_old.start + 2 ^ b_old.level = b_new.start then
        let w_in : Fin (2 ^ (b_old.level + 1)) → ℝ :=
          mergeBlockWeights (heq ▸ b_new.weights) b_old.weights
        have hbound' : b_old.start + 2 ^ (b_old.level + 1) ≤ n := by
          have := b_new.hbound; rw [heq] at this; rw [pow_succ, mul_two]; omega
        let B := revRowSlice A b_old.start (2 ^ (b_old.level + 1)) hbound'
        (weightedOrliczProcess B w_in Δ α).bind fun h ↦
          let b_merged : SWBlock n :=
            { level := b_old.level + 1
              start := b_old.start
              hbound := hbound'
              weights := weightedOrliczWeights B w_in Δ α h }
          swOrliczCarryPMF A Δ α b_merged rest
      else PMF.pure (b_new :: b_old :: rest)
    else PMF.pure (b_new :: b_old :: rest)
termination_by _ bs => bs.length

/-- Randomized Bentley–Saxe sliding-window Orlicz subspace embedding algorithm over the first
`t ≤ n` rows of `A` (`thm:orlicz:se:sw`, `main.tex:571-575`). -/
noncomputable def swOrliczPMF {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (Δ α : ℝ) :
    (t : ℕ) → t ≤ n → PMF (List (SWBlock n))
  | 0, _ => PMF.pure []
  | t + 1, ht =>
    (swOrliczPMF A Δ α t (Nat.le_of_succ_le ht)).bind fun blocks ↦
      let b₀ : SWBlock n :=
        { level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 }
      swOrliczCarryPMF A Δ α b₀ blocks

/-! ### Private Invariants and Modular Proof Helpers -/

/-- Number of binary carries triggered when inserting `b_new` into `blocks` (`t → t + 1`). -/
private def carryCount {n : ℕ} : ℕ → List (SWBlock n) → ℕ
  | _, [] => 0
  | lvl, b_old :: rest =>
    if lvl = b_old.level then 1 + carryCount (lvl + 1) rest else 0

/-- Deterministic binary carry-insert helper tracking valid block levels without reducers. -/
private def refCarry {n : ℕ} : SWBlock n → List (SWBlock n) → List (SWBlock n)
  | bn, [] => [bn]
  | bn, bo :: rs =>
    if heq : bn.level = bo.level then
      if hso : bo.start + 2 ^ bo.level = bn.start then
        have hbound' : bo.start + 2 ^ (bo.level + 1) ≤ n := by
          have := bn.hbound; rw [heq] at this; rw [pow_succ, mul_two]; omega
        let bm : SWBlock n :=
          { level := bo.level + 1, start := bo.start, hbound := hbound', weights := fun _ ↦ 1 }
        refCarry bm rs
      else bn :: bo :: rs
    else bn :: bo :: rs
termination_by _ rs => rs.length

private def refStateFn (n : ℕ) : (t : ℕ) → t ≤ n → List (SWBlock n)
  | 0, _ => []
  | t + 1, ht =>
    let b₀ : SWBlock n :=
      { level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 }
    refCarry b₀ (refStateFn n t (Nat.le_of_succ_le ht))

/-- Dyadic block invariant tracked through Bentley–Saxe merges: nonnegative weights, row-count
cap `R_blk`, `(1 ± ε_l1)^level` `L₁` prefix coreset, and `(1 ± δ')^level` Orlicz modular prefix
approximation on the union of window nets `𝒰`. -/
private def swGoodBlk {n d : ℕ} (G : OrliczFunction) (A : Matrix (Fin n) (Fin d) ℝ)
    (𝒰 : Finset (Fin d → ℝ)) (R_blk ε_l1 δ' : ℝ) (b : SWBlock n) : Prop :=
  (∀ k, 0 ≤ b.weights k) ∧
  ((Finset.univ.filter fun k : Fin (2 ^ b.level) ↦ b.weights k ≠ 0).card : ℝ) ≤ R_blk ∧
  (∀ (m : ℕ), m ≤ 2 ^ b.level → ∀ (x : Fin d → ℝ),
    (1 - ε_l1) ^ b.level * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * x c|) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        b.weights k * |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * x c| ∧
    ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        b.weights k * |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * x c| ≤
      (1 + ε_l1) ^ b.level * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * x c|)) ∧
  (∀ y ∈ 𝒰, ∀ (m : ℕ), m ≤ 2 ^ b.level →
    (1 - δ') ^ b.level * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        G |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * y c|) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        b.weights k * G |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * y c| ∧
    ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        b.weights k * G |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * y c| ≤
      (1 + δ') ^ b.level * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
        G |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * y c|))

/-- Additive prefix combination across `mergeBlockWeights`. -/
private theorem swMerge_additive_approx {n j s : ℕ} (hbound' : s + 2 ^ (j + 1) ≤ n)
    (w_new w_old : Fin (2 ^ j) → ℝ) (ψ : Fin n → ℝ) (c_lo c_hi : ℝ)
    (hnew : ∀ m ≤ 2 ^ j,
      c_lo * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          w_new k * ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ ∧
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          w_new k * ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ ≤
        c_hi * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩))
    (hold : ∀ m ≤ 2 ^ j,
      c_lo * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          w_old k * ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩ ∧
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          w_old k * ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩ ≤
        c_hi * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m),
          ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩))
    (m : ℕ) (hm : m ≤ 2 ^ (j + 1)) :
    c_lo * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
        ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
        mergeBlockWeights w_new w_old k * ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ ∧
    ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
        mergeBlockWeights w_new w_old k * ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ ≤
      c_hi * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
        ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) := by
  have hsplit : ∀ u : Fin (2 ^ (j + 1)) → ℝ,
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (j + 1)) ↦ k.val < m),
          u k * ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
          u ⟨k.val, by rw [pow_succ, mul_two]; omega⟩ *
            ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m - 2 ^ j),
          u ⟨2 ^ j + k.val, by rw [pow_succ, mul_two]; omega⟩ *
            ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩) := by
    intro u
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun k : Fin (2 ^ (j + 1)) ↦ k.val < m)
      (fun k : Fin (2 ^ (j + 1)) ↦ k.val < 2 ^ j)]
    congr 1
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · intro a _ b _ h; apply Fin.ext; simpa using congrArg Fin.val h
      · intro k hk
        have hkm : k.val < min m (2 ^ j) := (Finset.mem_filter.mp hk).2
        refine ⟨⟨k.val, by rw [pow_succ, mul_two]; omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro _ _; rfl
    · refine Finset.sum_bij (fun k hk ↦
          ⟨k.val - 2 ^ j, by
            have := (Finset.mem_filter.mp hk).2; rw [pow_succ, mul_two] at k; omega⟩) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
      · intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
      · intro k hk
        have hkm : k.val < m - 2 ^ j := (Finset.mem_filter.mp hk).2
        refine ⟨⟨2 ^ j + k.val, by rw [pow_succ, mul_two]; omega⟩, ?_,
          Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro k hk
        have hge := (Finset.mem_filter.mp hk).2
        have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
        congr 1
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega
  rw [hsplit (mergeBlockWeights w_new w_old)]
  have htr := hsplit (fun _ ↦ 1); simp only [one_mul] at htr; rw [htr]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
      mergeBlockWeights w_new w_old ⟨k.val, by rw [pow_succ, mul_two]; omega⟩ *
        ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < min m (2 ^ j)),
        w_new k * ψ ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ :=
    Finset.sum_congr rfl fun k _ ↦ by simp [mergeBlockWeights_apply, k.isLt]
  have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m - 2 ^ j),
      mergeBlockWeights w_new w_old ⟨2 ^ j + k.val, by rw [pow_succ, mul_two]; omega⟩ *
        ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m - 2 ^ j),
        w_old k * ψ ⟨s + 2 ^ j - 1 - k.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnot : ¬(2 ^ j + k.val < 2 ^ j) := by omega
    simp [mergeBlockWeights_apply, hnot]
  rw [h1, h2]
  have ha := hnew (min m (2 ^ j)) (min_le_right _ _)
  have hb := hold (m - 2 ^ j) (by rw [pow_succ, mul_two] at hm; omega)
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- Single dyadic merge failure probability bound (`≤ 3 * δ_step`). -/
private theorem swOrliczMerge_prob_le {n d : ℕ} (hn : 1 ≤ n) (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ) (𝒰 : Finset (Fin d → ℝ))
    {κ M Δ α ε δ_fail : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hint : ∀ i c, ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ M)
    (hΔ : 1 ≤ Δ) (hε0 : 0 < ε) (hδf : 0 < δ_fail) (hδf1 : δ_fail ≤ 1) (hα1 : 1 ≤ α)
    (h𝒰_card : (𝒰.card : ℝ) ≤ (n : ℝ) * (18 / ε) ^ d)
    (h𝒰_asp : ∀ y ∈ 𝒰, ∃ Δ₁ Δ₂ : ℝ, 0 < Δ₁ ∧ Δ₁ ≤ Δ₂ ∧ (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂) ≤ Δ ∧
      ∀ j : Fin n, (∑ c : Fin d, A j c * y c) ≠ 0 →
        Δ₁ ≤ |∑ c : Fin d, A j c * y c| ∧ |∑ c : Fin d, A j c * y c| ≤ Δ₂)
    (hα_orlicz :
      let L : ℕ := Nat.log 2 n + 1
      let δ' : ℝ := ε / (16 * (L : ℝ))
      let δ_step : ℝ := δ_fail / (3 * (n : ℝ))
      3 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 * (n : ℝ) ^ 2 / δ_step)) / δ' ^ 2 ≤ α)
    (hα_l1 :
      let L : ℕ := Nat.log 2 n + 1
      let ε_l1 : ℝ := 1 / (8 * (L : ℝ))
      let δ_step : ℝ := δ_fail / (3 * (n : ℝ))
      48 * ((d : ℝ) * Real.log (18 / ε_l1) + Real.log (2 * (n : ℝ) / δ_step)) / ε_l1 ^ 2 ≤ α)
    (hε1 : ε ≤ 1 / 2)
    (b_new b_old : SWBlock n) (heq : b_new.level = b_old.level)
    (hstart : b_old.start + 2 ^ b_old.level = b_new.start)
    (hbound' : b_old.start + 2 ^ (b_old.level + 1) ≤ n)
    (hgb_new : swGoodBlk G A 𝒰
      (32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
        3 * Real.log (3 * (n : ℝ) / δ_fail) + 1)
      (1 / (8 * ((Nat.log 2 n + 1 : ℕ) : ℝ)))
      (ε / (16 * ((Nat.log 2 n + 1 : ℕ) : ℝ))) b_new)
    (hgb_old : swGoodBlk G A 𝒰
      (32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
        3 * Real.log (3 * (n : ℝ) / δ_fail) + 1)
      (1 / (8 * ((Nat.log 2 n + 1 : ℕ) : ℝ)))
      (ε / (16 * ((Nat.log 2 n + 1 : ℕ) : ℝ))) b_old) :
    let j := b_old.level
    let s := b_old.start
    let w_in := mergeBlockWeights (heq ▸ b_new.weights) b_old.weights
    let B := revRowSlice A s (2 ^ (j + 1)) hbound'
    ((weightedOrliczProcess B w_in Δ α).toOuterMeasure
        {h : Fin (2 ^ (j + 1)) → Bool | ¬swGoodBlk G A 𝒰
          (32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
            3 * Real.log (3 * (n : ℝ) / δ_fail) + 1)
          (1 / (8 * ((Nat.log 2 n + 1 : ℕ) : ℝ)))
          (ε / (16 * ((Nat.log 2 n + 1 : ℕ) : ℝ)))
          { level := j + 1, start := s, hbound := hbound',
            weights := weightedOrliczWeights B w_in Δ α h }}).toReal ≤
      3 * (δ_fail / (3 * (n : ℝ))) := by
  classical
  dsimp only
  set L : ℕ := Nat.log 2 n + 1
  set δ' : ℝ := ε / (16 * (L : ℝ))
  set ε_l1 : ℝ := 1 / (8 * (L : ℝ))
  set δ_step : ℝ := δ_fail / (3 * (n : ℝ))
  set R_blk : ℝ :=
    32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
      3 * Real.log (3 * (n : ℝ) / δ_fail) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_le : δ' ≤ 1 / 2 := by
    have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    rw [show δ' = ε / (16 * (L : ℝ)) from rfl, div_le_iff₀ (by positivity)]; nlinarith
  have hεl1_pos : 0 < ε_l1 := by positivity
  have hεl1_le : ε_l1 ≤ 1 / 2 := by
    have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    rw [show ε_l1 = 1 / (8 * (L : ℝ)) from rfl, div_le_iff₀ (by positivity)]; nlinarith
  have hδs_pos : 0 < δ_step := by positivity
  have hδs_le1 : δ_step ≤ 1 := by
    rw [show δ_step = δ_fail / (3 * (n : ℝ)) from rfl, div_le_one (by positivity)]; nlinarith
  have hinv_δs : 1 / δ_step = 3 * (n : ℝ) / δ_fail := by
    dsimp only [δ_step]; field_simp [hδf.ne', hn_pos.ne']
  set j := b_old.level
  set s := b_old.start
  set len := 2 ^ (j + 1)
  have hlen_le_n : len ≤ n := by omega
  have hlen_le_nr : (len : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le_n
  have hj_le_L : j ≤ L := by
    have hpow : 2 ^ j ≤ n := by
      have : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
      omega
    exact (Nat.le_log_of_pow_le one_lt_two hpow).trans (Nat.le_succ _)
  set w_in : Fin len → ℝ := mergeBlockWeights (heq ▸ b_new.weights) b_old.weights
  set B : Matrix (Fin len) (Fin d) ℝ := revRowSlice A s len hbound'
  have hrew_new : ∀ k : Fin (2 ^ j),
      (heq ▸ b_new.weights : Fin (2 ^ j) → ℝ) k =
        b_new.weights ⟨k.val, by rw [heq]; exact k.isLt⟩ := fun k ↦ eqRec_fin_apply heq _ k
  have hstart_eq_2 : b_new.start + 2 ^ b_new.level = s + 2 ^ (j + 1) := by
    have h2 : 2 ^ (j + 1) = 2 ^ b_old.level + 2 ^ b_old.level := by
      dsimp only [j]; rw [pow_succ, mul_two]
    rw [heq]; omega
  have hw_in_nn : ∀ k, 0 ≤ w_in k := fun k ↦ by
    dsimp only [w_in]
    rw [mergeBlockWeights_apply]
    split_ifs with hk
    · rw [hrew_new]; exact hgb_new.1 _
    · exact hgb_old.1 _
  have hin_l1 : ∀ (m : ℕ), m ≤ len → ∀ (x : Fin d → ℝ),
      (1 - ε_l1) ^ j * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          |∑ c : Fin d, B k c * x c|) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          w_in k * |∑ c : Fin d, B k c * x c| ∧
      ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          w_in k * |∑ c : Fin d, B k c * x c| ≤
        (1 + ε_l1) ^ j * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          |∑ c : Fin d, B k c * x c|) := by
    intro m hm x
    have h1 := swMerge_additive_approx hbound' (heq ▸ b_new.weights) b_old.weights
      (fun i ↦ |∑ c : Fin d, A i c * x c|) ((1 - ε_l1) ^ j) ((1 + ε_l1) ^ j)
      (fun m' hm' ↦ by
        have h := hgb_new.2.2.1 m' (by rw [heq]; exact hm') x
        have h1w : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m'),
            (heq ▸ b_new.weights : Fin (2 ^ j) → ℝ) k *
              |∑ c : Fin d, A ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ c * x c| =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < m'),
              b_new.weights k *
                |∑ c : Fin d, revRowSlice A b_new.start (2 ^ b_new.level)
                  b_new.hbound k c * x c| := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by rw [heq]; exact k.isLt⟩)
            (fun _ hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
            (fun k hk ↦ ⟨⟨k.val, by rw [← heq]; exact k.isLt⟩, by simpa using hk, Fin.ext rfl⟩)
            (fun k _ ↦ by
              rw [hrew_new]; simp only [revRowSlice_apply]
              congr 1; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
              congr 1; exact congrArg (fun r ↦ A r c) (Fin.ext (by dsimp only; omega)))
        have h1t : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m'),
            |∑ c : Fin d, A ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ c * x c| =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < m'),
              |∑ c : Fin d, revRowSlice A b_new.start (2 ^ b_new.level)
                b_new.hbound k c * x c| := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by rw [heq]; exact k.isLt⟩)
            (fun _ hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
            (fun k hk ↦ ⟨⟨k.val, by rw [← heq]; exact k.isLt⟩, by simpa using hk, Fin.ext rfl⟩)
            (fun k _ ↦ by
              simp only [revRowSlice_apply]
              congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
              congr 1; exact congrArg (fun r ↦ A r c) (Fin.ext (by dsimp only; omega)))
        rw [h1w, h1t]
        exact ⟨by rw [← heq]; exact h.1, by rw [← heq]; exact h.2⟩)
      (fun m' hm' ↦ by
        simpa only [revRowSlice_apply] using hgb_old.2.2.1 m' hm' x)
      m hm
    simpa only [B, revRowSlice_apply] using h1
  have hin_orlicz : ∀ y ∈ 𝒰, ∀ (m : ℕ), m ≤ len →
      (1 - δ') ^ j * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          G |∑ c : Fin d, B k c * y c|) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          w_in k * G |∑ c : Fin d, B k c * y c| ∧
      ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          w_in k * G |∑ c : Fin d, B k c * y c| ≤
        (1 + δ') ^ j * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
          G |∑ c : Fin d, B k c * y c|) := by
    intro y hy m hm
    have h1 := swMerge_additive_approx hbound' (heq ▸ b_new.weights) b_old.weights
      (fun i ↦ G |∑ c : Fin d, A i c * y c|) ((1 - δ') ^ j) ((1 + δ') ^ j)
      (fun m' hm' ↦ by
        have h := hgb_new.2.2.2 y hy m' (by rw [heq]; exact hm')
        have h1w : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m'),
            (heq ▸ b_new.weights : Fin (2 ^ j) → ℝ) k *
              G |∑ c : Fin d, A ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ c * y c| =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < m'),
              b_new.weights k *
                G |∑ c : Fin d, revRowSlice A b_new.start (2 ^ b_new.level)
                  b_new.hbound k c * y c| := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by rw [heq]; exact k.isLt⟩)
            (fun _ hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
            (fun k hk ↦ ⟨⟨k.val, by rw [← heq]; exact k.isLt⟩, by simpa using hk, Fin.ext rfl⟩)
            (fun k _ ↦ by
              rw [hrew_new]; simp only [revRowSlice_apply]
              congr 1; congr 1; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
              congr 1; exact congrArg (fun r ↦ A r c) (Fin.ext (by dsimp only; omega)))
        have h1t : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) ↦ k.val < m'),
            G |∑ c : Fin d, A ⟨s + 2 ^ (j + 1) - 1 - k.val, by omega⟩ c * y c| =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b_new.level) ↦ k.val < m'),
              G |∑ c : Fin d, revRowSlice A b_new.start (2 ^ b_new.level)
                b_new.hbound k c * y c| := by
          refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by rw [heq]; exact k.isLt⟩)
            (fun _ hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
            (fun k hk ↦ ⟨⟨k.val, by rw [← heq]; exact k.isLt⟩, by simpa using hk, Fin.ext rfl⟩)
            (fun k _ ↦ by
              simp only [revRowSlice_apply]
              congr 1; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
              congr 1; exact congrArg (fun r ↦ A r c) (Fin.ext (by dsimp only; omega)))
        rw [h1w, h1t]
        exact ⟨by rw [← heq]; exact h.1, by rw [← heq]; exact h.2⟩)
      (fun m' hm' ↦ by
        simpa only [revRowSlice_apply] using hgb_old.2.2.2 y hy m' hm')
      m hm
    simpa only [B, revRowSlice_apply] using h1
  have hl1_pm : 1 / 2 ≤ (1 - ε_l1) ^ j ∧ (1 + ε_l1) ^ j ≤ 3 / 2 := by
    have h := pow_one_pm_bounds hL1 hj_le_L (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    rw [show (1 / 2 : ℝ) / (4 * (L : ℝ)) = ε_l1 by dsimp only [ε_l1]; ring] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsens_sum : ∑ i : Fin len, weightedOnlineL1Sensitivity w_in B i ≤
      4 * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) := by
    refine sum_weightedOnlineL1Sensitivity_revSlice_le A hκ hM hint hbound' hw_in_nn ?_ ?_
    · intro i x
      have h := (hin_l1 (i.val + 1) i.isLt x).1
      have hfilt : (Finset.univ.filter fun k : Fin len ↦ k.val < i.val + 1) =
          Finset.univ.filter (· ≤ i) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val]; omega
      rw [hfilt] at h
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ i), |∑ c : Fin d, B k c * x c| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact (mul_le_mul_of_nonneg_right hl1_pm.1 hnn).trans h
    · intro x
      have h := (hin_l1 len le_rfl x).2
      have hfilt : (Finset.univ.filter fun k : Fin len ↦ k.val < len) = Finset.univ := by
        ext k; simp
      rw [hfilt] at h
      have hnn : 0 ≤ ∑ k : Fin len, |∑ c : Fin d, B k c * x c| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact h.trans (mul_le_mul_of_nonneg_right hl1_pm.2 hnn)
  let E₁ : Set (Fin len → Bool) :=
    {h | ¬∀ (m : Fin len) (x : Fin d → ℝ),
      (1 - ε_l1) * (∑ k ∈ Finset.univ.filter (· ≤ m), w_in k * |∑ c : Fin d, B k c * x c|) ≤
        ∑ k ∈ Finset.univ.filter (· ≤ m),
          weightedOrliczWeights B w_in Δ α h k * |∑ c : Fin d, B k c * x c| ∧
      ∑ k ∈ Finset.univ.filter (· ≤ m),
          weightedOrliczWeights B w_in Δ α h k * |∑ c : Fin d, B k c * x c| ≤
        (1 + ε_l1) * (∑ k ∈ Finset.univ.filter (· ≤ m), w_in k * |∑ c : Fin d, B k c * x c|)}
  let E₂ : Set (Fin len → Bool) :=
    {h | ¬∀ y ∈ 𝒰, ∀ (m : Fin len),
      |(∑ k : Fin (m.val + 1),
        (weightedOrliczWeights B w_in Δ α h ⟨k.val, lt_of_lt_of_le k.isLt m.isLt⟩ -
          w_in ⟨k.val, lt_of_lt_of_le k.isLt m.isLt⟩) *
          G |∑ c : Fin d, B ⟨k.val, lt_of_lt_of_le k.isLt m.isLt⟩ c * y c|)| ≤
        δ' * (∑ k : Fin (m.val + 1), w_in ⟨k.val, lt_of_lt_of_le k.isLt m.isLt⟩ *
          G |∑ c : Fin d, B ⟨k.val, lt_of_lt_of_le k.isLt m.isLt⟩ c * y c|)}
  let S_sens := ∑ i : Fin len, weightedOnlineL1Sensitivity w_in B i
  let E₃ : Set (Fin len → Bool) :=
    {h | (∀ (m : Fin len) (x : Fin d → ℝ),
          (1 / 2 : ℝ) * (∑ k ∈ Finset.univ.filter (· ≤ m), w_in k * |∑ c : Fin d, B k c * x c|) ≤
            ∑ k ∈ Finset.univ.filter (· ≤ m),
              weightedOrliczWeights B w_in Δ α h k * |∑ c : Fin d, B k c * x c|) ∧
        8 * α * Δ * S_sens + 3 * Real.log (1 / δ_step) ≤
          ((Finset.univ.filter fun i : Fin len ↦ h i = true).card : ℝ)}
  have hP1 : ((weightedOrliczProcess B w_in Δ α).toOuterMeasure E₁).toReal ≤ δ_step := by
    have hmax_le : max 1 (len : ℝ) ≤ (n : ℝ) := max_le hn1 hlen_le_nr
    have hα' : 48 * ((d : ℝ) * Real.log (18 / ε_l1) +
        Real.log (2 * max 1 (len : ℝ) / δ_step)) / ε_l1 ^ 2 ≤ α := by
      refine le_trans ?_ hα_l1
      gcongr
    exact weightedOrliczProcess_l1_prefix_coreset_eps B hw_in_nn hΔ hεl1_pos hεl1_le hδs_pos
      hα1 hα'
  have hP2 : ((weightedOrliczProcess B w_in Δ α).toOuterMeasure E₂).toReal ≤ δ_step := by
    let Ev (p : (Fin d → ℝ) × Fin len) : Set (Fin len → Bool) :=
      {h | ¬(|(∑ k : Fin (p.2.val + 1),
        (weightedOrliczWeights B w_in Δ α h ⟨k.val, lt_of_lt_of_le k.isLt p.2.isLt⟩ -
          w_in ⟨k.val, lt_of_lt_of_le k.isLt p.2.isLt⟩) *
          G |∑ c : Fin d, B ⟨k.val, lt_of_lt_of_le k.isLt p.2.isLt⟩ c * p.1 c|)| ≤
        δ' * (∑ k : Fin (p.2.val + 1), w_in ⟨k.val, lt_of_lt_of_le k.isLt p.2.isLt⟩ *
          G |∑ c : Fin d, B ⟨k.val, lt_of_lt_of_le k.isLt p.2.isLt⟩ c * p.1 c|))}
    have hsub2 : E₂ ⊆ ⋃ p ∈ (𝒰 ×ˢ (Finset.univ : Finset (Fin len))), Ev p := by
      intro h hh
      simp only [E₂, Set.mem_ofPred_eq, not_forall] at hh
      obtain ⟨y, hy, m, hm⟩ := hh
      exact Set.mem_iUnion₂.mpr ⟨(y, m), Finset.mem_product.mpr ⟨hy, Finset.mem_univ m⟩, hm⟩
    have heach : ∀ p ∈ 𝒰 ×ˢ (Finset.univ : Finset (Fin len)),
        ((weightedOrliczProcess B w_in Δ α).toOuterMeasure (Ev p)).toReal ≤
          2 * Real.exp (-α * δ' ^ 2 / 3) := by
      intro p hp
      obtain ⟨hy, _⟩ := Finset.mem_product.mp hp
      obtain ⟨Δ₁, Δ₂, hΔ₁, _, hΔ_ge, hbdd⟩ := h𝒰_asp p.1 hy
      exact weightedOrlicz_fixed_vec_rel_prob_le p.2.isLt G B hw_in_nn hΔ₁ hΔ_ge (by linarith)
        hα1 hδ'_pos hδ'_le p.1 (fun k _ hnz ↦ hbdd ⟨s + len - 1 - k.val, by omega⟩ hnz)
    have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((weightedOrliczProcess B w_in Δ α).toOuterMeasure.mono hsub2)
    have hcard_prod : ((𝒰 ×ˢ (Finset.univ : Finset (Fin len))).card : ℝ) ≤
        (n : ℝ) ^ 2 * (18 / ε) ^ d := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
      calc (𝒰.card : ℝ) * (len : ℝ)
          ≤ ((n : ℝ) * (18 / ε) ^ d) * (n : ℝ) :=
            mul_le_mul h𝒰_card hlen_le_nr (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * (18 / ε) ^ d := by ring
    have hexp_le : 2 * ((n : ℝ) ^ 2 * (18 / ε) ^ d) * Real.exp (-α * δ' ^ 2 / 3) ≤ δ_step := by
      have h18_pos : 0 < 18 / ε := by positivity
      have hlog_ineq : Real.log (2 * (n : ℝ) ^ 2 / δ_step) + (d : ℝ) * Real.log (18 / ε) ≤
          α * δ' ^ 2 / 3 := by
        have h1 := (div_le_iff₀ (sq_pos_of_pos hδ'_pos)).mp hα_orlicz
        linarith
      have h2 : Real.exp (-α * δ' ^ 2 / 3) ≤
          (δ_step / (2 * (n : ℝ) ^ 2)) * (18 / ε) ^ (-(d : ℝ)) := by
        have heq_e : (δ_step / (2 * (n : ℝ) ^ 2)) * (18 / ε) ^ (-(d : ℝ)) =
            Real.exp (-(Real.log (2 * (n : ℝ) ^ 2 / δ_step) + (d : ℝ) * Real.log (18 / ε))) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div,
            ← neg_mul, Real.rpow_def_of_pos h18_pos, mul_comm (Real.log (18 / ε))]
        rw [heq_e]; exact Real.exp_le_exp.mpr (by linarith)
      have hpow_mul : (18 / ε) ^ d * (18 / ε) ^ (-(d : ℝ)) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h18_pos, add_neg_cancel, Real.rpow_zero]
      calc 2 * ((n : ℝ) ^ 2 * (18 / ε) ^ d) * Real.exp (-α * δ' ^ 2 / 3)
          ≤ 2 * ((n : ℝ) ^ 2 * (18 / ε) ^ d) *
              ((δ_step / (2 * (n : ℝ) ^ 2)) * (18 / ε) ^ (-(d : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = δ_step * ((18 / ε) ^ d * (18 / ε) ^ (-(d : ℝ))) := by field_simp [hn_pos.ne']
        _ = δ_step := by rw [hpow_mul, mul_one]
    calc ((weightedOrliczProcess B w_in Δ α).toOuterMeasure E₂).toReal
        ≤ ((weightedOrliczProcess B w_in Δ α).toOuterMeasure
            (⋃ p ∈ (𝒰 ×ˢ (Finset.univ : Finset (Fin len))), Ev p)).toReal := hmono
      _ ≤ ∑ p ∈ 𝒰 ×ˢ (Finset.univ : Finset (Fin len)),
            ((weightedOrliczProcess B w_in Δ α).toOuterMeasure (Ev p)).toReal :=
          toOuterMeasure_biUnion_toReal_le _ _ Ev
      _ ≤ ∑ _p ∈ 𝒰 ×ˢ (Finset.univ : Finset (Fin len)), (2 * Real.exp (-α * δ' ^ 2 / 3)) :=
          Finset.sum_le_sum heach
      _ = ((𝒰 ×ˢ (Finset.univ : Finset (Fin len))).card : ℝ) * (2 * Real.exp (-α * δ' ^ 2 / 3))
        := by
          simp [Finset.sum_const]
      _ ≤ ((n : ℝ) ^ 2 * (18 / ε) ^ d) * (2 * Real.exp (-α * δ' ^ 2 / 3)) :=
          mul_le_mul_of_nonneg_right hcard_prod (by positivity)
      _ = 2 * ((n : ℝ) ^ 2 * (18 / ε) ^ d) * Real.exp (-α * δ' ^ 2 / 3) := by ring
      _ ≤ δ_step := hexp_le
  have hP3 : ((weightedOrliczProcess B w_in Δ α).toOuterMeasure E₃).toReal ≤ δ_step :=
    weightedOrliczProcess_rowCount_le B hw_in_nn hΔ (by linarith) hδs_pos hδs_le1
  have hsub : {h : Fin len → Bool | ¬swGoodBlk G A 𝒰 R_blk ε_l1 δ'
        { level := j + 1, start := s, hbound := hbound',
          weights := weightedOrliczWeights B w_in Δ α h }} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro h hh
    simp only [Set.mem_ofPred_eq] at hh
    by_cases h1 : h ∈ E₁
    · exact Or.inl h1
    · by_cases h2 : h ∈ E₂
      · exact Or.inr (Or.inl h2)
      · by_contra h3
        have h1' := not_not.mp h1
        have h2' := not_not.mp h2
        have hl1_half : ∀ (m : Fin len) (x : Fin d → ℝ),
            (1 / 2 : ℝ) * (∑ k ∈ Finset.univ.filter (· ≤
              m), w_in k * |∑ c : Fin d, B k c * x c|) ≤
              ∑ k ∈ Finset.univ.filter (· ≤ m),
                weightedOrliczWeights B w_in Δ α h k * |∑ c : Fin d, B k c * x c| := by
          intro m x
          have hm1 := (h1' m x).1
          have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ m), w_in k * |∑ c : Fin d, B k c * x c| :=
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_in_nn k) (abs_nonneg _)
          exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans hm1
        have hcard_lt : ((Finset.univ.filter fun i : Fin len ↦ h i = true).card : ℝ) <
            8 * α * Δ * S_sens + 3 * Real.log (1 / δ_step) := by
          by_contra hge
          push Not at hge
          exact h3 (Or.inr (Or.inr ⟨hl1_half, hge⟩))
        apply hh
        refine ⟨weightedOrliczWeightsPrefix_nonneg B hw_in_nn Δ α len h, ?_, ?_, ?_⟩
        · have hsupp_le : (Finset.univ.filter fun i : Fin len ↦
              weightedOrliczWeights B w_in Δ α h i ≠ 0).card ≤
              (Finset.univ.filter fun i : Fin len ↦ h i = true).card := by
            refine Finset.card_le_card fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hf
            exact hi (weightedOrliczWeights_zero_of_false B w_in Δ α h i
              (Bool.eq_false_iff.mpr hf))
          have hsupp_r : ((Finset.univ.filter fun i : Fin len ↦
              weightedOrliczWeights B w_in Δ α h i ≠ 0).card : ℝ) ≤
              ((Finset.univ.filter fun i : Fin len ↦ h i = true).card : ℝ) := by
            exact_mod_cast hsupp_le
          have h8 := mul_le_mul_of_nonneg_left hsens_sum (show 0 ≤ 8 * α * Δ by positivity)
          dsimp only [R_blk]; rw [← hinv_δs]; linarith
        · intro m hm x
          have hm' : m ≤ len := hm
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · have hm1 := h1' ⟨m - 1, by omega⟩ x
            have hfilt : (Finset.univ.filter fun k : Fin len ↦ k.val < m) =
                Finset.univ.filter (· ≤ (⟨m - 1, by omega⟩ : Fin len)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.le_iff_val_le_val]; omega
            have hin := hin_l1 m hm' x
            rw [hfilt] at hin
            have hlo := mul_le_mul_of_nonneg_left hin.1 (show 0 ≤ 1 - ε_l1 by linarith)
            have hhi := mul_le_mul_of_nonneg_left hin.2 (show 0 ≤ 1 + ε_l1 by linarith)
            change (1 - ε_l1) ^ (j + 1) * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                |∑ c : Fin d, B k c * x c|) ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                weightedOrliczWeights B w_in Δ α h k * |∑ c : Fin d, B k c * x c| ∧
              ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                weightedOrliczWeights B w_in Δ α h k * |∑ c : Fin d, B k c * x c| ≤
              (1 + ε_l1) ^ (j + 1) * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                |∑ c : Fin d, B k c * x c|)
            rw [hfilt, pow_succ' (1 - ε_l1) j, pow_succ' (1 + ε_l1) j]
            exact ⟨by linarith [hm1.1, hlo], by linarith [hm1.2, hhi]⟩
        · intro y hy m hm
          have hm' : m ≤ len := hm
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp
          · have hmlen : m - 1 + 1 ≤ len := by omega
            have hm2 := h2' y hy ⟨m - 1, by omega⟩
            have hsum_eq : ∀ (u : Fin len → ℝ),
                ∑ k : Fin (m - 1 + 1), u ⟨k.val, lt_of_lt_of_le k.isLt hmlen⟩ *
                    G |∑ c : Fin d, B ⟨k.val, lt_of_lt_of_le k.isLt hmlen⟩ c * y c| =
                ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                    u k * G |∑ c : Fin d, B k c * y c| := by
              intro u
              refine Finset.sum_bij (fun k _ ↦ ⟨k.val, lt_of_lt_of_le k.isLt hmlen⟩)
                (fun k _ ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by dsimp only; have := k.isLt; omega⟩)
                (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun k hk ↦ ⟨⟨k.val, by have := (Finset.mem_filter.mp hk).2; omega⟩,
                  Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ ↦ rfl)
            have hdiff_eq : ∑ k : Fin (m - 1 + 1),
                (weightedOrliczWeights B w_in Δ α h ⟨k.val, lt_of_lt_of_le k.isLt hmlen⟩ -
                  w_in ⟨k.val, lt_of_lt_of_le k.isLt hmlen⟩) *
                  G |∑ c : Fin d, B ⟨k.val, lt_of_lt_of_le k.isLt hmlen⟩ c * y c| =
                (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                  weightedOrliczWeights B w_in Δ α h k * G |∑ c : Fin d, B k c * y c|) -
                (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                  w_in k * G |∑ c : Fin d, B k c * y c|) := by
              rw [← hsum_eq, ← hsum_eq, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hdiff_eq, hsum_eq, abs_le] at hm2
            have hin := hin_orlicz y hy m hm'
            have hlo := mul_le_mul_of_nonneg_left hin.1 (show 0 ≤ 1 - δ' by linarith)
            have hhi := mul_le_mul_of_nonneg_left hin.2 (show 0 ≤ 1 + δ' by linarith)
            change (1 - δ') ^ (j + 1) * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                G |∑ c : Fin d, B k c * y c|) ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                weightedOrliczWeights B w_in Δ α h k * G |∑ c : Fin d, B k c * y c| ∧
              ∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                weightedOrliczWeights B w_in Δ α h k * G |∑ c : Fin d, B k c * y c| ≤
              (1 + δ') ^ (j + 1) * (∑ k ∈ Finset.univ.filter (fun k : Fin len ↦ k.val < m),
                G |∑ c : Fin d, B k c * y c|)
            rw [pow_succ' (1 - δ') j, pow_succ' (1 + δ') j]
            exact ⟨by linarith [hm2.1, hlo], by linarith [hm2.2, hhi]⟩
  have hμ := ((weightedOrliczProcess B w_in Δ α).toOuterMeasure.mono hsub).trans
    ((MeasureTheory.measure_union_le (μ :=
      (weightedOrliczProcess B w_in Δ α).toOuterMeasure) E₁ (E₂ ∪ E₃)).trans
      (add_le_add le_rfl
        (MeasureTheory.measure_union_le
          (μ := (weightedOrliczProcess B w_in Δ α).toOuterMeasure) E₂ E₃)))
  have htop23 : (weightedOrliczProcess B w_in Δ α).toOuterMeasure E₂ +
      (weightedOrliczProcess B w_in Δ α).toOuterMeasure E₃ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
  have htop123 : (weightedOrliczProcess B w_in Δ α).toOuterMeasure E₁ +
      ((weightedOrliczProcess B w_in Δ α).toOuterMeasure E₂ +
        (weightedOrliczProcess B w_in Δ α).toOuterMeasure E₃) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, htop23⟩
  have htot := (ENNReal.toReal_mono htop123 hμ).trans_eq <| by
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) htop23,
      ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
  exact htot.trans (by linarith)

/-- Any two valid Bentley–Saxe states at time `t` have the exact same binary block-level list. -/
private theorem swLevels_det {n : ℕ} : ∀ (t : ℕ) (bs₁ bs₂ : List (SWBlock n)),
    SWStateValid t bs₁ → SWStateValid t bs₂ →
    bs₁.map SWBlock.level = bs₂.map SWBlock.level := by
  have hsum2 : ∀ (t : ℕ) (bs : List (SWBlock n)), SWStateValid t bs →
      t = (bs.map fun b ↦ 2 ^ b.level).sum := by
    intro t bs hv
    induction bs generalizing t with
    | nil => exact hv
    | cons b rest ih =>
      obtain ⟨hend, _, hrest⟩ := hv
      simp only [List.map_cons, List.sum_cons]
      have := ih b.start hrest; omega
  have hstrict_gt : ∀ (bs : List (SWBlock n)) (k : ℕ),
      (∀ b ∈ bs, k < b.level) → (bs.map fun b ↦ 2 ^ b.level).sum % 2 ^ (k + 1) = 0 := by
    intro bs k hgt
    induction bs with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hb : k + 1 ≤ b.level := hgt b (List.mem_cons_self ..)
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ b.level := Nat.pow_dvd_pow 2 hb
      have h1 : 2 ^ b.level % 2 ^ (k + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h2 := ih fun b' hb' ↦ hgt b' (List.mem_cons_of_mem _ hb')
      rw [Nat.add_mod, h1, h2]; simp
  intro t bs₁
  induction bs₁ generalizing t with
  | nil =>
    intro bs₂ hv₁ hv₂
    cases hv₁
    cases bs₂ with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hend, _, _⟩ := hv₂
      have : 0 < 2 ^ b.level := pow_pos (by omega) _
      omega
  | cons b₁ rest₁ ih =>
    intro bs₂ hv₁ hv₂
    cases bs₂ with
    | nil =>
      cases hv₂; obtain ⟨hend, _, _⟩ := hv₁
      have : 0 < 2 ^ b₁.level := pow_pos (by omega) _
      omega
    | cons b₂ rest₂ =>
      obtain ⟨hend₁, hlt₁, hrest₁⟩ := hv₁
      obtain ⟨hend₂, hlt₂, hrest₂⟩ := hv₂
      have ht1 := hsum2 t (b₁ :: rest₁) ⟨hend₁, hlt₁, hrest₁⟩
      have ht2 := hsum2 t (b₂ :: rest₂) ⟨hend₂, hlt₂, hrest₂⟩
      simp only [List.map_cons, List.sum_cons] at ht1 ht2
      have hlev_eq : b₁.level = b₂.level := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm1 := hstrict_gt rest₁ b₁.level hlt₁
          have hm2 := hstrict_gt (b₂ :: rest₂) b₁.level fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hm
            · exact hlt
            · exact lt_trans hlt (hlt₂ b hm)
          simp only [List.map_cons, List.sum_cons] at hm2
          have hpow_pos : 0 < 2 ^ b₁.level := pow_pos (by omega) _
          have hpow_lt : 2 ^ b₁.level < 2 ^ (b₁.level + 1) := by rw [pow_succ, mul_two]; omega
          have hmod0 : t % 2 ^ (b₁.level + 1) = 0 := by rw [ht2]; exact hm2
          have hmod1 : t % 2 ^ (b₁.level + 1) = 2 ^ b₁.level := by
            rw [ht1, Nat.add_mod, hm1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hpow_lt]
          omega
        · have hm2 := hstrict_gt rest₂ b₂.level hlt₂
          have hm1 := hstrict_gt (b₁ :: rest₁) b₂.level fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hm
            · exact hgt
            · exact lt_trans hgt (hlt₁ b hm)
          simp only [List.map_cons, List.sum_cons] at hm1
          have hpow_pos : 0 < 2 ^ b₂.level := pow_pos (by omega) _
          have hpow_lt : 2 ^ b₂.level < 2 ^ (b₂.level + 1) := by rw [pow_succ, mul_two]; omega
          have hmod0 : t % 2 ^ (b₂.level + 1) = 0 := by rw [ht1]; exact hm1
          have hmod1 : t % 2 ^ (b₂.level + 1) = 2 ^ b₂.level := by
            rw [ht2, Nat.add_mod, hm2, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hpow_lt]
          omega
      have hstart_eq : b₁.start = b₂.start := by rw [hlev_eq] at hend₁; omega
      simp only [List.map_cons, hlev_eq]
      congr 1
      exact ih b₁.start rest₂ hrest₁ (hstart_eq ▸ hrest₂)

private theorem carryCount_eq_of_levels {n : ℕ} :
    ∀ (bs₁ bs₂ : List (SWBlock n)) (k : ℕ),
      bs₁.map SWBlock.level = bs₂.map SWBlock.level →
      carryCount k bs₁ = carryCount k bs₂ := by
  intro bs₁
  induction bs₁ with
  | nil =>
    intro bs₂ k h
    cases bs₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b₁ r₁ ih =>
    intro bs₂ k h
    cases bs₂ with
    | nil => simp at h
    | cons b₂ r₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [carryCount, h.1]
      split_ifs
      · congr 1; exact ih r₂ (k + 1) h.2
      · rfl

private theorem refStateFn_valid {n : ℕ} :
    ∀ (t : ℕ) (ht : t ≤ n), SWStateValid t (refStateFn n t ht) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hcarry_v : ∀ (rest : List (SWBlock n)) (b_new : SWBlock n) (s : ℕ),
        SWStateValid b_new.start rest → b_new.start + 2 ^ b_new.level = s →
        (∀ b' ∈ rest, b_new.level ≤ b'.level) →
        SWStateValid s (refCarry b_new rest) := by
      intro rest
      induction rest with
      | nil => intro b s hr he _; rw [refCarry]; exact ⟨he, fun _ h ↦ by simp at h, hr⟩
      | cons bo rs ihr =>
        intro bn s hr he hle
        obtain ⟨hso, hlo, hvr⟩ := hr
        unfold refCarry
        by_cases heq : bn.level = bo.level
        · simp only [heq, hso, ↓reduceDIte]
          have hbound' : bo.start + 2 ^ (bo.level + 1) ≤ n := by
            have := bn.hbound; rw [heq] at this; rw [pow_succ, mul_two]; omega
          let bm : SWBlock n :=
            { level := bo.level + 1, start := bo.start, hbound := hbound',
              weights := fun _ ↦ 1 }
          exact ihr bm s hvr
            (by dsimp only [bm]; rw [pow_succ, mul_two]; rw [heq] at he; omega)
            (fun b' hb' ↦ Nat.succ_le_of_lt (hlo b' hb'))
        · simp only [heq, ↓reduceDIte]
          have hlt : bn.level < bo.level := lt_of_le_of_ne (hle bo (List.mem_cons_self ..)) heq
          exact ⟨he, fun b' hb' ↦ by
            rcases List.mem_cons.mp hb' with rfl | hm
            · exact hlt
            · exact lt_trans hlt (hlo b' hm), ⟨hso, hlo, hvr⟩⟩
    exact hcarry_v (refStateFn n t (Nat.le_of_succ_le ht))
      ({ level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 } : SWBlock n)
      (t + 1) (ih (Nat.le_of_succ_le ht)) (by simp) (fun _ _ ↦ Nat.zero_le _)

private theorem refStateFn_len_step {n : ℕ} (t : ℕ) (ht : t + 1 ≤ n) :
    (refStateFn n (t + 1) ht).length + carryCount 0 (refStateFn n t (Nat.le_of_succ_le ht)) =
      (refStateFn n t (Nat.le_of_succ_le ht)).length + 1 := by
  have hgen : ∀ (rest : List (SWBlock n)) (bn : SWBlock n), SWStateValid bn.start rest →
      (refCarry bn rest).length + carryCount bn.level rest = rest.length + 1 := by
    intro rest
    induction rest with
    | nil => intro _ _; simp [refCarry, carryCount]
    | cons bo rs ihr =>
      intro bn hr
      obtain ⟨hso, _, hvr⟩ := hr
      unfold refCarry
      by_cases heq : bn.level = bo.level
      · simp only [heq, hso, ↓reduceDIte]
        have hbound' : bo.start + 2 ^ (bo.level + 1) ≤ n := by
          have := bn.hbound; rw [heq] at this; rw [pow_succ, mul_two]; omega
        let bm : SWBlock n :=
          { level := bo.level + 1, start := bo.start, hbound := hbound',
            weights := fun _ ↦ 1 }
        have h1 := ihr bm hvr
        dsimp only [bm] at h1
        simp only [carryCount, ↓reduceIte, List.length_cons]
        omega
      · simp [carryCount, heq]
  exact hgen (refStateFn n t (Nat.le_of_succ_le ht))
    ({ level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 } : SWBlock n)
    (refStateFn_valid t (Nat.le_of_succ_le ht))

/-- Deterministic conclusion: any valid good state at time `n` yields a `(1 ± ε)` Orlicz subspace
embedding simultaneously on all sliding windows `W ∈ {1, ..., n}` and stores `≤ L * R_blk` rows. -/
private theorem swOrlicz_goodState_implies_window {n d : ℕ} (hn : 1 ≤ n) (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ) (netOf : Fin n → Finset (Fin d → ℝ))
    {κ M Δ α ε δ_fail : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hΔ : 1 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδf : 0 < δ_fail) (hδf1 : δ_fail ≤ 1)
    (hα1 : 1 ≤ α)
    (hnet : ∀ W : Fin n, IsOrliczEpsNet G (windowWeights n (W.val + 1)) A (ε / 6) (netOf W))
    (blocks : List (SWBlock n)) (hv_n : SWStateValid n blocks)
    (hgb_n : ∀ b ∈ blocks, swGoodBlk G A (Finset.univ.biUnion netOf)
      (32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
        3 * Real.log (3 * (n : ℝ) / δ_fail) + 1)
      (1 / (8 * ((Nat.log 2 n + 1 : ℕ) : ℝ)))
      (ε / (16 * ((Nat.log 2 n + 1 : ℕ) : ℝ))) b) :
    (∀ (W : Fin n) (x : Fin d → ℝ),
      |weightedOrliczNorm G (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ x) -
        weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)| ≤
        ε * weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)) ∧
    (swStateRowCount blocks : ℝ) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) *
        (32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
          3 * Real.log (3 * (n : ℝ) / δ_fail) + 1) := by
  classical
  set L : ℕ := Nat.log 2 n + 1
  set δ' : ℝ := ε / (16 * (L : ℝ))
  set R_blk : ℝ :=
    32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
      3 * Real.log (3 * (n : ℝ) / δ_fail) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ.1
  refine ⟨?_, ?_⟩
  · intro W x
    have hsw_nn : ∀ i : Fin n, 0 ≤ swStateWindowWeights (W.val + 1) blocks i := by
      intro i
      rw [swStateWindowWeights_apply]
      have hgen : ∀ bs : List (SWBlock n),
          (∀ b ∈ bs, swGoodBlk G A (Finset.univ.biUnion netOf) R_blk
            (1 / (8 * (L : ℝ))) δ' b) →
          0 ≤ (bs.map fun b ↦ swBlockWindowWeights (W.val + 1) b i).sum := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : 0 ≤ swBlockWindowWeights (W.val + 1) b i := by
            rw [swBlockWindowWeights_apply]; split_ifs
            · exact (hbs b (List.mem_cons_self ..)).1 _
            · exact le_rfl
          exact add_nonneg h1 (ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb'))
      exact hgen blocks hgb_n
    have hsupp : ∀ i : Fin n, windowWeights n (W.val + 1) i = 0 →
        swStateWindowWeights (W.val + 1) blocks i = 0 := by
      intro i hi
      have hlt : ¬(n - (W.val + 1) ≤ i.val) := by
        rw [windowWeights_apply] at hi
        split_ifs at hi with h
        · norm_num at hi
        · exact h
      rw [swStateWindowWeights_apply]
      have h0 : ∀ b ∈ blocks, swBlockWindowWeights (W.val + 1) b i = 0 := fun b _ ↦ by
        rw [swBlockWindowWeights_apply]; simp [hlt]
      exact List.sum_eq_zero fun r hr ↦ by
        rw [List.mem_map] at hr; obtain ⟨b, hb, rfl⟩ := hr; exact h0 b hb
    have hacc : ∀ y ∈ netOf W,
        |weightedOrliczNorm G (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ y) - 1| ≤
          ε / 4 := by
      intro y hy
      have hy𝒰 : y ∈ Finset.univ.biUnion netOf := Finset.mem_biUnion.mpr ⟨W, Finset.mem_univ W, hy⟩
      have hmod_err :
          |weightedOrliczModular G (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ y) 1 -
            weightedOrliczModular G (windowWeights n (W.val + 1)) (A *ᵥ y) 1| ≤ ε / 4 := by
        let φ (i : Fin n) : ℝ := G |(A *ᵥ y) i|
        have hmod_sw : weightedOrliczModular G (swStateWindowWeights (W.val + 1) blocks)
            (A *ᵥ y) 1 = ∑ i : Fin n, swStateWindowWeights (W.val + 1) blocks i * φ i := by
          rw [weightedOrliczModular_eq]; refine Finset.sum_congr rfl fun i _ ↦ by simp [φ]
        have hmod_win : weightedOrliczModular G (windowWeights n (W.val + 1)) (A *ᵥ y) 1 =
            ∑ i : Fin n, windowWeights n (W.val + 1) i * φ i := by
          rw [weightedOrliczModular_eq]; refine Finset.sum_congr rfl fun i _ ↦ by simp [φ]
        have hwin1 : ∑ i : Fin n, windowWeights n (W.val + 1) i * φ i = 1 := by
          rw [← hmod_win]
          have hnorm1 := (hnet W).1 y hy
          have hne : ∃ i : Fin n, 0 < windowWeights n (W.val + 1) i ∧ (A *ᵥ y) i ≠ 0 := by
            by_contra h
            have hz := weightedOrliczNorm_eq_zero_of_not_exists G h
            linarith
          simpa [hnorm1] using
            (weightedOrliczNorm_spec G (windowWeights_nonneg n (W.val + 1)) hne).2.1
        rw [hmod_sw, hmod_win, swStateValid_sum_eq hv_n (W.val + 1) φ,
          swStateValid_true_sum_eq hv_n (W.val + 1) φ]
        have hblk : ∀ b ∈ blocks,
            (1 - ε / 4) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) ≤
              ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ∧
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ ≤
              (1 + ε / 4) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) := by
          intro b hb
          let m : ℕ := min (2 ^ b.level) (b.start + 2 ^ b.level - (n - (W.val + 1)))
          have hfilt : (Finset.univ.filter fun k : Fin (2 ^ b.level) ↦
                n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val) =
              Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]; omega
          rw [hfilt]
          have hgb := (hgb_n b hb).2.2.2 y hy𝒰 m (min_le_left _ _)
          have hlev : b.level ≤ L :=
            (Nat.le_log_of_pow_le one_lt_two
              (swStateValid_level_le hv_n b hb)).trans (Nat.le_succ _)
          have hpm := pow_one_pm_bounds hL1 hlev (by positivity : 0 ≤ ε / 4) (by linarith)
          have hδ'_eq : (ε / 4) / (4 * (L : ℝ)) = δ' := by dsimp only [δ']; ring
          rw [hδ'_eq] at hpm
          have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦ k.val < m),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ :=
            Finset.sum_nonneg fun k _ ↦ G.apply_nonneg _
          have hφ_eq : ∀ k : Fin (2 ^ b.level),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩ =
              G |∑ c : Fin d, revRowSlice A b.start (2 ^ b.level) b.hbound k c * y c| :=
                fun k ↦ by
            simp [φ, revRowSlice_apply, Matrix.mulVec, dotProduct]
          simp_rw [hφ_eq] at hnn ⊢
          exact ⟨(mul_le_mul_of_nonneg_right hpm.1 hnn).trans hgb.1,
            hgb.2.trans (mul_le_mul_of_nonneg_right hpm.2 hnn)⟩
        have hsum_list : ∀ bs : List (SWBlock n),
            (∀ b ∈ bs,
              (1 - ε / 4) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩) ≤
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val,
                    by have := b.hbound; omega⟩ ∧
              ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val,
                    by have := b.hbound; omega⟩ ≤
                (1 + ε / 4) * (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩)) →
            (1 - ε / 4) * (bs.map fun b ↦
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum ≤
              (bs.map fun b ↦
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val,
                    by have := b.hbound; omega⟩).sum ∧
            (bs.map fun b ↦
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  b.weights k * φ ⟨b.start + 2 ^ b.level - 1 - k.val,
                    by have := b.hbound; omega⟩).sum ≤
              (1 + ε / 4) * (bs.map fun b ↦
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
                  n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
                  φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons b rest ih =>
            have h1 := hbs b (List.mem_cons_self ..)
            have h2 := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
            simp only [List.map_cons, List.sum_cons, mul_add]
            exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
        have hres := hsum_list blocks hblk
        have htrue_sum1 : (blocks.map fun b ↦
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ b.level) ↦
              n - (W.val + 1) ≤ b.start + 2 ^ b.level - 1 - k.val),
              φ ⟨b.start + 2 ^ b.level - 1 - k.val, by have := b.hbound; omega⟩).sum = 1 := by
          rw [← swStateValid_true_sum_eq hv_n (W.val + 1) φ, hwin1]
        rw [htrue_sum1, mul_one, mul_one] at hres
        rw [abs_le]; exact ⟨by linarith [hres.1], by linarith [hres.2]⟩
      exact weightedOrliczNorm_approx_of_modular G (windowWeights_nonneg n (W.val + 1)) hsw_nn
        ((hnet W).1 y hy) (by positivity) (by linarith) hmod_err
    have hch := orlicz_subspace_of_net G (windowWeights_nonneg n (W.val + 1)) hsw_nn hsupp A
      (by positivity : 0 < ε / 6) (by linarith) (by positivity : 0 ≤ ε / 4) (hnet W) hacc x
    have hhi_coef : (1 + ε / 4) / (1 - ε / 6) ≤ 1 + ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ε]
    have hlo_coef : 1 - ε ≤ (1 - ε / 4) - (ε / 6) * ((1 + ε / 4) / (1 - ε / 6)) := by
      have h1 : (ε / 6) * ((1 + ε / 4) / (1 - ε / 6)) ≤ (ε / 6) * (1 + ε) :=
        mul_le_mul_of_nonneg_left hhi_coef (by positivity)
      nlinarith
    have hnn := weightedOrliczNorm_nonneg G (windowWeights_nonneg n (W.val + 1)) (y := A *ᵥ x)
    rw [abs_le]
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hlo_coef hnn, hch.1],
      by linarith [mul_le_mul_of_nonneg_right hhi_coef hnn, hch.2]⟩
  · have hlen : (blocks.length : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast swStateValid_length_le hv_n hn
    have hR_nn : 0 ≤ R_blk := by
      have hlog1 : 0 ≤ Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) :=
        Real.log_nonneg <| by
          have : 0 ≤ 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M) := by positivity
          linarith
      have hlog2 : 0 ≤ Real.log (3 * (n : ℝ) / δ_fail) :=
        Real.log_nonneg ((one_le_div hδf).mpr (by linarith))
      dsimp only [R_blk]; positivity
    have hsum_le : ∀ bs : List (SWBlock n),
        (∀ b ∈ bs, swGoodBlk G A (Finset.univ.biUnion netOf) R_blk
          (1 / (8 * (L : ℝ))) δ' b) →
        (swStateRowCount bs : ℝ) ≤ (bs.length : ℝ) * R_blk := by
      intro bs hbs
      induction bs with
      | nil => simp [swStateRowCount]
      | cons b rest ih =>
        have h1 := (hbs b (List.mem_cons_self ..)).2.1
        have h2 := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
        simp only [swStateRowCount, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one] at h2 ⊢
        linarith
    exact (hsum_le blocks hgb_n).trans (mul_le_mul_of_nonneg_right hlen hR_nn)

/-- **Theorem `thm:orlicz:se:sw` (`main.tex:571-575`, Subspace Embedding for Orlicz Norms in the
Sliding Window Model)**:
Given `n ≥ 1`, `A ∈ ℝ^{n × d}` with integer entries of magnitude `≤ M` and stream condition number
`≤ κ`, accuracy `ε ∈ (0, 1/2]`, failure budget `δ_fail ∈ (0, 1]`, aspect ratio `Δ ≥ 1` valid on
each window `(ε / 6)`-net `𝒩_W` (`W ∈ {1, ..., n}`), and oversampling parameter `α` satisfying
`α ≥ O((d * log (18 / ε) + log (n / δ_fail)) * (log n)² / ε²)`:
with probability at least `1 - δ_fail`, the randomized Bentley–Saxe sliding-window algorithm
`swOrliczPMF A Δ α n le_rfl` outputs active blocks `blocks` such that:
1. For **every** sliding window `W` (`1 ≤ W ≤ n`) and **every** `x : Fin d → ℝ`,
   `|‖A *ᵥ x‖_{G, swStateWindowWeights W blocks} - ‖A *ᵥ x‖_{G, windowWeights n W}| ≤
     ε * ‖A *ᵥ x‖_{G, windowWeights n W}`;
2. The total number of stored weighted rows across all `≤ Nat.log 2 n + 1` active blocks is at most
   `(Nat.log 2 n + 1) * (32 * α * Δ * d * log (1 + 3 * κ * n * √d * M) +
     3 * log (3 * n / δ_fail) + 1)`
   (i.e. `O((d² Δ / ε²) log⁵ n log κ)` for `ε > 1 / n`, `δ_fail = 1 / poly(n)`, `M = poly(n)`). -/
theorem thm_orlicz_se_sw {n d : ℕ} (hn : 1 ≤ n) (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ)
    {κ M Δ α ε δ_fail : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hint : ∀ i c, ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ M)
    (hΔ : 1 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδf : 0 < δ_fail) (hδf1 : δ_fail ≤ 1)
    (hα1 : 1 ≤ α)
    (hα_orlicz :
      let L : ℕ := Nat.log 2 n + 1
      let δ' : ℝ := ε / (16 * (L : ℝ))
      let δ_step : ℝ := δ_fail / (3 * (n : ℝ))
      3 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 * (n : ℝ) ^ 2 / δ_step)) / δ' ^ 2 ≤ α)
    (hα_l1 :
      let L : ℕ := Nat.log 2 n + 1
      let ε_l1 : ℝ := 1 / (8 * (L : ℝ))
      let δ_step : ℝ := δ_fail / (3 * (n : ℝ))
      48 * ((d : ℝ) * Real.log (18 / ε_l1) + Real.log (2 * (n : ℝ) / δ_step)) / ε_l1 ^ 2 ≤ α)
    (hasp : ∀ W : Fin n, ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (18 / ε) ^ d ∧
      IsOrliczEpsNet G (windowWeights n (W.val + 1)) A (ε / 6) 𝒩 ∧
      HasNetAspectRatio G A n Δ 𝒩) :
    ((swOrliczPMF A Δ α n le_rfl).toOuterMeasure
        {blocks : List (SWBlock n) | ¬(
          (∀ (W : Fin n) (x : Fin d → ℝ),
            |weightedOrliczNorm G (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ x) -
              weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)| ≤
              ε * weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)) ∧
          (swStateRowCount blocks : ℝ) ≤
            ((Nat.log 2 n + 1 : ℕ) : ℝ) *
              (32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
                3 * Real.log (3 * (n : ℝ) / δ_fail) + 1))}).toReal ≤ δ_fail := by
  classical
  set L : ℕ := Nat.log 2 n + 1
  set δ' : ℝ := ε / (16 * (L : ℝ))
  set ε_l1 : ℝ := 1 / (8 * (L : ℝ))
  set δ_step : ℝ := δ_fail / (3 * (n : ℝ))
  set R_blk : ℝ :=
    32 * α * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
      3 * Real.log (3 * (n : ℝ) / δ_fail) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ.1
  have hδs_pos : 0 < δ_step := by positivity
  let netOf (W : Fin n) : Finset (Fin d → ℝ) := Classical.choose (hasp W)
  have hnet_spec : ∀ W : Fin n,
      ((netOf W).card : ℝ) ≤ (18 / ε) ^ d ∧
      IsOrliczEpsNet G (windowWeights n (W.val + 1)) A (ε / 6) (netOf W) ∧
      HasNetAspectRatio G A n Δ (netOf W) :=
    fun W ↦ Classical.choose_spec (hasp W)
  let 𝒰 : Finset (Fin d → ℝ) := Finset.univ.biUnion netOf
  have h𝒰_card : (𝒰.card : ℝ) ≤ (n : ℝ) * (18 / ε) ^ d := by
    calc (𝒰.card : ℝ)
        ≤ (∑ W : Fin n, (netOf W).card : ℕ) := Nat.cast_le.mpr Finset.card_biUnion_le
      _ = ∑ W : Fin n, ((netOf W).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _W : Fin n, (18 / ε) ^ d := Finset.sum_le_sum fun W _ ↦ (hnet_spec W).1
      _ = (n : ℝ) * (18 / ε) ^ d := by simp [Finset.sum_const, Finset.card_univ]
  have h𝒰_asp : ∀ y ∈ 𝒰, ∃ Δ₁ Δ₂ : ℝ, 0 < Δ₁ ∧ Δ₁ ≤ Δ₂ ∧ (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂) ≤ Δ ∧
      ∀ j : Fin n, (∑ c : Fin d, A j c * y c) ≠ 0 →
        Δ₁ ≤ |∑ c : Fin d, A j c * y c| ∧ |∑ c : Fin d, A j c * y c| ≤ Δ₂ := by
    intro y hy
    obtain ⟨W, _, hyW⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨Δ₁, Δ₂, h1, h2, h3, h4⟩ := (hnet_spec W).2.2
    exact ⟨Δ₁, Δ₂, h1, h2, h3, fun j hnz ↦ h4 y hyW j j.isLt hnz⟩
  -- Carry-insert probabilistic invariant.
  have hcarry_prob : ∀ (rest : List (SWBlock n)) (b_new : SWBlock n) (t : ℕ),
      SWStateValid b_new.start rest →
      b_new.start + 2 ^ b_new.level = t →
      (∀ b' ∈ rest, b_new.level ≤ b'.level) →
      swGoodBlk G A 𝒰 R_blk ε_l1 δ' b_new →
      (∀ b' ∈ rest, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b') →
      ((swOrliczCarryPMF A Δ α b_new rest).toOuterMeasure
        {bs | ¬(SWStateValid t bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')}).toReal ≤
        (carryCount b_new.level rest : ℝ) * (3 * δ_step) := by
    intro rest
    induction rest with
    | nil =>
      intro b_new t hrest hend _ hgb _
      have h0 : (PMF.pure [b_new]).toOuterMeasure
          {bs | ¬(SWStateValid t bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')} = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        split_ifs with hm
        · exact False.elim (hm ⟨⟨hend, fun _ h ↦ by simp at h, hrest⟩,
            fun b' hb' ↦ by simp only [List.mem_singleton] at hb'; rwa [hb']⟩)
        · rfl
      rw [swOrliczCarryPMF, h0]
      simp [carryCount]
    | cons b_old rest ih =>
      intro b_new t hrest hend hle hgb_new hgb_all
      obtain ⟨hstart_old, hlt_old, hvalid_rest⟩ := hrest
      have hgb_old := hgb_all b_old (List.mem_cons_self ..)
      have hgb_rest := fun b' hb' ↦ hgb_all b' (List.mem_cons_of_mem _ hb')
      unfold swOrliczCarryPMF
      by_cases heq : b_new.level = b_old.level
      · simp only [heq, hstart_old, ↓reduceDIte]
        have hbound' : b_old.start + 2 ^ (b_old.level + 1) ≤ n := by
          have := b_new.hbound; rw [heq] at this; rw [pow_succ, mul_two]; omega
        set B := revRowSlice A b_old.start (2 ^ (b_old.level + 1)) hbound'
        set w_in := mergeBlockWeights (heq ▸ b_new.weights) b_old.weights
        have hstep1 := swOrliczMerge_prob_le hn G A 𝒰 hκ hM hint hΔ hε0 hδf hδf1 hα1 h𝒰_card
          h𝒰_asp hα_orlicz hα_l1 hε1 b_new b_old heq hstart_old hbound' hgb_new hgb_old
        have hbind := toOuterMeasure_bind_bad_le (weightedOrliczProcess B w_in Δ α)
          (fun h ↦
            let bm : SWBlock n :=
              { level := b_old.level + 1, start := b_old.start, hbound := hbound',
                weights := weightedOrliczWeights B w_in Δ α h }
            swOrliczCarryPMF A Δ α bm rest)
          (fun h ↦ swGoodBlk G A 𝒰 R_blk ε_l1 δ'
            { level := b_old.level + 1, start := b_old.start, hbound := hbound',
              weights := weightedOrliczWeights B w_in Δ α h })
          (fun bs ↦ SWStateValid t bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')
          (δ₂ := (carryCount (b_old.level + 1) rest : ℝ) * (3 * δ_step))
          (by positivity) hstep1
          (fun h hh ↦
            let bm : SWBlock n :=
              { level := b_old.level + 1, start := b_old.start, hbound := hbound',
                weights := weightedOrliczWeights B w_in Δ α h }
            ih bm t hvalid_rest
              (by dsimp only [bm]; rw [pow_succ, mul_two]; rw [heq] at hend; omega)
              (fun b' hb' ↦ Nat.succ_le_of_lt (hlt_old b' hb')) hh hgb_rest)
        simp only [carryCount, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [heq, ↓reduceDIte]
        have hlt_new : b_new.level < b_old.level :=
          lt_of_le_of_ne (hle b_old (List.mem_cons_self ..)) heq
        have hgood_cons : SWStateValid t (b_new :: b_old :: rest) ∧
            ∀ b' ∈ b_new :: b_old :: rest, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b' := by
          refine ⟨⟨hend, fun b' hb' ↦ ?_, ⟨hstart_old, hlt_old, hvalid_rest⟩⟩, ?_⟩
          · rcases List.mem_cons.mp hb' with rfl | hmem
            · exact hlt_new
            · exact lt_trans hlt_new (hlt_old b' hmem)
          · intro b' hb'
            rcases List.mem_cons.mp hb' with rfl | hmem
            · exact hgb_new
            · exact hgb_all b' hmem
        have h0 : (PMF.pure (b_new :: b_old :: rest)).toOuterMeasure
            {bs | ¬(SWStateValid t bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')} = 0 := by
          rw [PMF.toOuterMeasure_pure_apply]
          split_ifs with hm
          · exact False.elim (hm hgood_cons)
          · rfl
        rw [h0]
        simp [carryCount, heq]
  -- Main induction on `t ≤ n`.
  have hind : ∀ (t : ℕ) (ht : t ≤ n),
      (refStateFn n t ht).length ≤ t ∧
      ((swOrliczPMF A Δ α t ht).toOuterMeasure
        {bs | ¬(SWStateValid t bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')}).toReal ≤
        ((t - (refStateFn n t ht).length : ℕ) : ℝ) * (3 * δ_step) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨le_rfl, ?_⟩
      have h0 : (PMF.pure ([] : List (SWBlock n))).toOuterMeasure
          {bs | ¬(SWStateValid 0 bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')} = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        split_ifs with hm
        · exact False.elim (hm ⟨rfl, fun _ h ↦ by simp at h⟩)
        · rfl
      rw [swOrliczPMF, h0]
      simp
    | succ t ih =>
      intro ht
      obtain ⟨hlen_t, hprob_t⟩ := ih (Nat.le_of_succ_le ht)
      have hstep_len := refStateFn_len_step t ht
      have hlen_succ : (refStateFn n (t + 1) ht).length ≤ t + 1 := by omega
      refine ⟨hlen_succ, ?_⟩
      let c_t : ℕ := carryCount 0 (refStateFn n t (Nat.le_of_succ_le ht))
      have hbind := toOuterMeasure_bind_bad_le
        (swOrliczPMF A Δ α t (Nat.le_of_succ_le ht))
        (fun blocks ↦
          let b₀ : SWBlock n :=
            { level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 }
          swOrliczCarryPMF A Δ α b₀ blocks)
        (fun bs ↦ SWStateValid t bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')
        (fun bs ↦ SWStateValid (t + 1) bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')
        (by positivity : 0 ≤ (c_t : ℝ) * (3 * δ_step))
        hprob_t
        (fun bs ⟨hv_bs, hgb_bs⟩ ↦ by
          let b₀ : SWBlock n :=
            { level := 0, start := t, hbound := by simpa using ht, weights := fun _ ↦ 1 }
          have hgb0 : swGoodBlk G A 𝒰 R_blk ε_l1 δ' b₀ := by
            refine ⟨fun _ ↦ zero_le_one, ?_, fun m _ x ↦ by simp [b₀], fun y _ m _ ↦ by simp [b₀]⟩
            have hcard1 : ((Finset.univ.filter fun k : Fin (2 ^ b₀.level) ↦
                b₀.weights k ≠ 0).card : ℝ) ≤ 1 := by
              have h1 : (Finset.univ.filter fun k : Fin (2 ^ b₀.level) ↦
                  b₀.weights k ≠ 0).card ≤ 1 :=
                (Finset.card_filter_le _ _).trans_eq <| by
                  rw [Finset.card_univ, Fintype.card_fin]; simp [b₀]
              exact_mod_cast h1
            have hlog1 : 0 ≤ Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) :=
              Real.log_nonneg <| by
                have : 0 ≤ 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M) := by positivity
                linarith
            have hlog2 : 0 ≤ Real.log (3 * (n : ℝ) / δ_fail) :=
              Real.log_nonneg ((one_le_div hδf).mpr (by linarith))
            have hnn : 0 ≤ 32 * α * Δ * (d : ℝ) *
                Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) := by positivity
            exact hcard1.trans (by dsimp only [R_blk]; linarith)
          have hc_eq : carryCount 0 bs = c_t :=
            carryCount_eq_of_levels bs (refStateFn n t (Nat.le_of_succ_le ht)) 0
              (swLevels_det t bs _ hv_bs (refStateFn_valid t (Nat.le_of_succ_le ht)))
          rw [← hc_eq]
          exact hcarry_prob bs b₀ (t + 1) hv_bs (by simp [b₀]) (fun _ _ ↦ Nat.zero_le _)
            hgb0 hgb_bs)
      have hnat_eq : (t - (refStateFn n t (Nat.le_of_succ_le ht)).length) + c_t =
          (t + 1) - (refStateFn n (t + 1) ht).length := by omega
      have hcast : (((t - (refStateFn n t (Nat.le_of_succ_le ht)).length : ℕ) : ℝ) + (c_t : ℝ)) =
          (((t + 1) - (refStateFn n (t + 1) ht).length : ℕ) : ℝ) := by exact_mod_cast hnat_eq
      dsimp only [swOrliczPMF]
      rw [← hcast, add_mul]
      exact hbind
  obtain ⟨_, hprob_n⟩ := hind n le_rfl
  have hprob_le : ((swOrliczPMF A Δ α n le_rfl).toOuterMeasure
      {bs | ¬(SWStateValid n bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')}).toReal ≤
      δ_fail := by
    refine hprob_n.trans ?_
    have hle : ((n - (refStateFn n n le_rfl).length : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n _
    have h1 := mul_le_mul_of_nonneg_right hle (show 0 ≤ 3 * δ_step by positivity)
    have h2 : (n : ℝ) * (3 * δ_step) = δ_fail := by
      dsimp only [δ_step]; field_simp [hn_pos.ne']
    linarith
  have hsub_final :
      {blocks : List (SWBlock n) | ¬(
        (∀ (W : Fin n) (x : Fin d → ℝ),
          |weightedOrliczNorm G (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ x) -
            weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)| ≤
            ε * weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)) ∧
        (swStateRowCount blocks : ℝ) ≤ (L : ℝ) * R_blk)} ⊆
      {bs | ¬(SWStateValid n bs ∧ ∀ b' ∈ bs, swGoodBlk G A 𝒰 R_blk ε_l1 δ' b')} := by
    intro blocks hbad ⟨hv_n, hgb_n⟩
    exact hbad (swOrlicz_goodState_implies_window hn G A netOf hκ hM hΔ hε0 hε1 hδf hδf1 hα1
      (fun W ↦ (hnet_spec W).2.1) blocks hv_n hgb_n)
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((swOrliczPMF A Δ α n le_rfl).toOuterMeasure.mono hsub_final)).trans hprob_le

/-- **Introduction Orlicz Theorem (`main.tex:337-341`, Streaming and Sliding-Window Orlicz
Subspace Embeddings)**:
Combines **Theorem `thm:orlicz:se`** (`thm_orlicz_se`, streaming model) and **Theorem
`thm:orlicz:se:sw`** (`thm_orlicz_se_sw`, sliding-window model) into a single statement matching
the introduction theorem (`main.tex:337-341`). -/
theorem thm_orlicz_intro {n d : ℕ} (hn : 1 ≤ n) (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ)
    {κ M Δ α_s α_sw ε δ_fail : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hint : ∀ i c, ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ M)
    (hΔ : 1 ≤ Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδf : 0 < δ_fail) (hδf1 : δ_fail ≤ 1)
    (hαs1 : 1 ≤ α_s)
    (hαs_orlicz : 48 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 * (n : ℝ) / δ_fail)) / ε ^ 2 ≤
      α_s)
    (hαs_l1 : 192 * ((d : ℝ) * Real.log 36 + Real.log (2 * (n : ℝ) / δ_fail)) ≤ α_s)
    (hαsw1 : 1 ≤ α_sw)
    (hαsw_orlicz :
      let L : ℕ := Nat.log 2 n + 1
      let δ' : ℝ := ε / (16 * (L : ℝ))
      let δ_step : ℝ := δ_fail / (3 * (n : ℝ))
      3 * ((d : ℝ) * Real.log (18 / ε) + Real.log (2 * (n : ℝ) ^ 2 / δ_step)) / δ' ^ 2 ≤ α_sw)
    (hαsw_l1 :
      let L : ℕ := Nat.log 2 n + 1
      let ε_l1 : ℝ := 1 / (8 * (L : ℝ))
      let δ_step : ℝ := δ_fail / (3 * (n : ℝ))
      48 * ((d : ℝ) * Real.log (18 / ε_l1) + Real.log (2 * (n : ℝ) / δ_step)) / ε_l1 ^ 2 ≤ α_sw)
    (hasp_pref : ∀ m : Fin n, ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (18 / ε) ^ d ∧
      IsOrliczEpsNet G (prefixWeights (m.val + 1) (fun _ ↦ 1)) A (ε / 6) 𝒩 ∧
      HasNetAspectRatio G A (m.val + 1) Δ 𝒩)
    (hasp_win : ∀ W : Fin n, ∃ 𝒩 : Finset (Fin d → ℝ),
      (𝒩.card : ℝ) ≤ (18 / ε) ^ d ∧
      IsOrliczEpsNet G (windowWeights n (W.val + 1)) A (ε / 6) 𝒩 ∧
      HasNetAspectRatio G A n Δ 𝒩) :
    ((orliczStreamingProcess A Δ α_s).toOuterMeasure
        {h : Fin n → Bool | ¬(
          (∀ (m : Fin n) (x : Fin d → ℝ),
            |weightedOrliczNorm G (prefixWeights (m.val + 1)
                (weightedOrliczWeights A (fun _ ↦ 1) Δ α_s h)) (A *ᵥ x) -
              weightedOrliczNorm G (prefixWeights (m.val + 1) (fun _ ↦ 1)) (A *ᵥ x)| ≤
              ε * weightedOrliczNorm G (prefixWeights (m.val + 1) (fun _ ↦ 1)) (A *ᵥ x)) ∧
          ((Finset.univ.filter fun i : Fin n ↦
              weightedOrliczWeights A (fun _ ↦ 1) Δ α_s h i ≠ 0).card : ℝ) ≤
            32 * α_s * Δ * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
              3 * Real.log (1 / δ_fail))}).toReal ≤ 3 * δ_fail ∧
    ((swOrliczPMF A Δ α_sw n le_rfl).toOuterMeasure
        {blocks : List (SWBlock n) | ¬(
          (∀ (W : Fin n) (x : Fin d → ℝ),
            |weightedOrliczNorm G (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ x) -
              weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)| ≤
              ε * weightedOrliczNorm G (windowWeights n (W.val + 1)) (A *ᵥ x)) ∧
          (swStateRowCount blocks : ℝ) ≤
            ((Nat.log 2 n + 1 : ℕ) : ℝ) *
              (32 * α_sw * Δ * (d : ℝ) * Real.log (1 + 3 * κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) +
                3 * Real.log (3 * (n : ℝ) / δ_fail) + 1))}).toReal ≤ δ_fail := by
  have hmax : max 1 (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast hn)
  exact ⟨thm_orlicz_se G A hκ hM hint hΔ hε0 hε1 hδf hδf1 hαs1 (by rwa [hmax]) (by rwa [hmax])
      hasp_pref,
    thm_orlicz_se_sw hn G A hκ hM hint hΔ hε0 hε1 hδf hδf1 hαsw1 hαsw_orlicz hαsw_l1 hasp_win⟩

end Papers.arxiv_2109_01635
