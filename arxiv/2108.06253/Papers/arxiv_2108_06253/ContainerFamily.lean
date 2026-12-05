module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.ContainerAlgorithm

/-!
# Asymmetric Container Family for Product Sets in Groups

Formalizes Theorem 2.2 (`\label{thm:containerfamily}`) and `claim:treedepth` (`arXiv:2108.06253`),
with additive transfer `thm_containerfamily_add`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».containerIsLeaf`, `Papers.«arxiv-2108.06253».containerStep`,
  `Papers.«arxiv-2108.06253».containerTreeAt`: leaf predicate, branching step, and depth-`k` nodes.
* `Papers.«arxiv-2108.06253».claim_treedepth`: leaf bound at `⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log n⌋₊ + 3`
  (implying `⌊2 ^ 18 * ε⁻¹ ^ 2 * Real.log n⌋₊` via `le_floor_two_pow_eighteen`).
* `Papers.«arxiv-2108.06253».thm_containerfamily`,
  `Papers.«arxiv-2108.06253».thm_containerfamily_add`: Theorem 2.2 for `[Group G]` / `[AddGroup G]`.

## Source correspondence

* `main.tex:212-294`: `\label{thm:containerfamily}`, codegree bounds, `\label{claim:treedepth}`.
* Boundary regimes `n ≤ 2` and `1 ≤ ε` permitted by `log n ≤ s₂ ≤ m ≤ s₁^2 log n` are handled
  directly; `(ii)`–`(iv)` (`<` vs `≤`) coincide, and `claim_treedepth` holds at `2 ^ 17`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Numerical, combinatorial, and codegree bounds -/

section Helpers

private lemma log_gt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (n : ℝ))

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2))
    (by nlinarith [Real.exp_pos (1 / 2)] : Real.exp (1 / 2) < 2)

private lemma params_bounds {n s₁ s₂ m : ℕ} (hn : 3 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ)) (hsm : s₂ ≤ m)
    (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ)) :
    let q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; let b := ⌈Real.sqrt (q : ℝ)⌉₊
    1 < Real.log (n : ℝ) ∧ 1 ≤ s₁ ∧ 2 ≤ s₂ ∧ 2 ≤ m ∧ 1 ≤ q ∧ q ≤ m ∧
      (q : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∧ (m : ℝ) < 2 * (q : ℝ) * Real.log (n : ℝ) ∧
      1 ≤ b ∧ b ≤ s₁ ∧ (q : ℝ) ≤ (b : ℝ) ^ 2 := by
  have hlog1 := log_gt_one_of_three_le hn; have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hs₂_ge : 2 ≤ s₂ := Nat.succ_le_of_lt (by exact_mod_cast hlog1.trans_le hlog : 1 < s₂)
  have hs₁_ge : 1 ≤ s₁ := by
    have h1 : Real.log (n : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) :=
      hlog.trans ((Nat.cast_le.mpr hsm).trans hm_ub)
    have h2 : (1 : ℝ) ≤ (s₁ : ℝ) ^ 2 := by nlinarith
    by_contra h0; have hs0 : s₁ = 0 := (by omega); rw [hs0] at h2; norm_num at h2
  set q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; set b := ⌈Real.sqrt (q : ℝ)⌉₊
  have hq_ge : 1 ≤ q := Nat.le_floor ((le_div_iff₀ hlog_pos).mpr
    (by simpa using hlog.trans (Nat.cast_le.mpr hsm)))
  have hq_div : (q : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg m) hlog_pos.le)
  have hm_lt : (m : ℝ) < 2 * (q : ℝ) * Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    exact (div_lt_iff₀ hlog_pos).mp ((Nat.lt_floor_add_one _).trans_le (by linarith))
  have hb_le : b ≤ s₁ := Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg s₁,
    hq_div.trans ((div_le_iff₀ hlog_pos).mpr hm_ub)⟩)
  have hq_bsq : (q : ℝ) ≤ (b : ℝ) ^ 2 := by
    simpa [Real.mul_self_sqrt (Nat.cast_nonneg q), sq] using
      mul_self_le_mul_self (Real.sqrt_nonneg _) (Nat.le_ceil (Real.sqrt (q : ℝ)))
  exact ⟨hlog1, hs₁_ge, hs₂_ge, hs₂_ge.trans hsm, hq_ge,
    Nat.cast_le.mp (hq_div.trans (div_le_self (Nat.cast_nonneg m) hlog1.le)), hq_div,
    hm_lt, Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq_ge)), hb_le, hq_bsq⟩

private lemma sum_choose_le_pow {M b : ℕ} (hM : 3 ≤ M) (hb : 2 ≤ b) :
    ∑ j ∈ range (b + 1), M.choose j ≤ M ^ b := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [show (2 + 1 : ℕ) = 3 by rfl, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM; rw [show 3 + k - 1 = k + 2 by omega]
    have hdiv := Nat.mul_div_le ((3 + k) * (k + 2)) 2; nlinarith
  | succ b hb ih =>
    rw [sum_range_succ]
    have hfac : 2 ≤ (b + 1).factorial :=
      (by decide : 2 ≤ (3 : ℕ).factorial).trans (Nat.factorial_le (by omega))
    have hch : 2 * M.choose (b + 1) ≤ M ^ (b + 1) := (Nat.mul_le_mul_right _ hfac).trans
      ((Nat.descFactorial_eq_factorial_mul_choose M (b + 1)).symm ▸ Nat.descFactorial_le_pow _ _)
    have hpow : 2 * (∑ j ∈ range (b + 1), M.choose j) ≤ M ^ (b + 1) :=
      (Nat.mul_le_mul_left 2 ih).trans
        ((Nat.mul_le_mul_right _ (by omega : 2 ≤ M)).trans_eq (pow_succ' M b).symm)
    omega

private lemma card_powerset_filter_le {α : Type*} (U : Finset α)
    {M b : ℕ} (hU : #U ≤ M) (hM : 3 ≤ M) (hb : 1 ≤ b) :
    #(U.powerset.filter (fun S ↦ #S ≤ b)) ≤ if b = 1 then M + 1 else M ^ b := by
  classical
  have hsub : U.powerset.filter (fun S ↦ #S ≤ b) ⊆
      (range (b + 1)).biUnion (fun j ↦ U.powersetCard j) := fun S hS ↦ by
    rw [mem_filter, mem_powerset] at hS
    exact mem_biUnion.mpr ⟨#S, mem_range.mpr (Nat.lt_succ_of_le hS.2),
      mem_powersetCard.mpr ⟨hS.1, rfl⟩⟩
  have hsum : #(U.powerset.filter (fun S ↦ #S ≤ b)) ≤ ∑ j ∈ range (b + 1), M.choose j :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      ((by simp [card_powersetCard] : ∑ j ∈ range (b + 1), #(U.powersetCard j) =
          ∑ j ∈ range (b + 1), (#U).choose j) ▸ sum_le_sum fun j _ ↦ Nat.choose_le_choose j hU))
  split_ifs with hb1
  · subst hb1; simpa [sum_range_succ, Nat.add_comm] using hsum
  · exact hsum.trans (sum_choose_le_pow hM (by omega))

private lemma one_add_sq_mul_sq_add_one_le_pow_five {n : ℕ} (hn : 3 ≤ n) :
    (n + 1) * (n + 1) * (n ^ 2 + 1) ≤ n ^ 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; ring_nf; omega

private lemma extract_triple_coord {G : Type*} [Mul G] [DecidableEq G] {V₁ V₂ V₃ : Finset G}
    {L : Finset (Fin 3 × G)} :
    (#(L ∩ tripleParts V₁ V₂ V₃ 0) = 1 → ∃ a ∈ V₁, ∀ e ∈ (mulTripleHypergraph V₁ V₂ V₃).edges,
      L ⊆ (mulTripleHypergraph V₁ V₂ V₃).inc e → e.1 = a) ∧
    (#(L ∩ tripleParts V₁ V₂ V₃ 1) = 1 → ∃ b ∈ V₂, ∀ e ∈ (mulTripleHypergraph V₁ V₂ V₃).edges,
      L ⊆ (mulTripleHypergraph V₁ V₂ V₃).inc e → e.2.1 = b) ∧
    (#(L ∩ tripleParts V₁ V₂ V₃ 2) = 1 → ∃ c ∈ V₃, ∀ e ∈ (mulTripleHypergraph V₁ V₂ V₃).edges,
      L ⊆ (mulTripleHypergraph V₁ V₂ V₃).inc e → e.2.2 = c) := by
  have hinc : ∀ {i : Fin 3} {x : G} {e : G × G × G}, e ∈ (mulTripleHypergraph V₁ V₂ V₃).edges →
      (i, x) ∈ (mulTripleHypergraph V₁ V₂ V₃).inc e →
      (i = 0 → e.1 = x) ∧ (i = 1 → e.2.1 = x) ∧ (i = 2 → e.2.2 = x) := by
    intro i x e he hm; rw [mulTripleHypergraph_inc_of_mem he] at hm
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
      first | (intro _; rfl) | (intro h; exact absurd h (by decide))
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨_, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(L ∩ tripleParts V₁ V₂ V₃ 0))
    rw [mem_inter, tripleParts_zero, mem_image] at hu; rcases hu.2 with ⟨a, ha, rfl⟩
    exact ⟨a, ha, fun e he hi ↦ (hinc he (hi hu.1)).1 rfl⟩
  · obtain ⟨_, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(L ∩ tripleParts V₁ V₂ V₃ 1))
    rw [mem_inter, tripleParts_one, mem_image] at hu; rcases hu.2 with ⟨b, hb, rfl⟩
    exact ⟨b, hb, fun e he hi ↦ (hinc he (hi hu.1)).2.1 rfl⟩
  · obtain ⟨_, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(L ∩ tripleParts V₁ V₂ V₃ 2))
    rw [mem_inter, tripleParts_two, mem_image] at hu; rcases hu.2 with ⟨c, hc, rfl⟩
    exact ⟨c, hc, fun e he hi ↦ (hinc he (hi hu.1)).2.2 rfl⟩

private lemma mulTripleHypergraph_maxCodegree_ge_two {G : Type*} [Group G] [DecidableEq G]
    (V₁ V₂ V₃ : Finset G) {y : Fin 3 → ℕ} (hy1 : ∀ i, y i ≤ 1) (hy2 : 2 ≤ y 0 + y 1 + y 2) :
    maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y ≤ 1 := by
  rw [maxCodegree_le_iff]; intro L _ hLy; rw [codegree_def, Finset.card_le_one]
  intro e₁ he₁ e₂ he₂; rw [mem_filter] at he₁ he₂
  have h1 := (mem_mulTripleHypergraph_edges_iff.mp he₁.1).2.2.2
  have h2 := (mem_mulTripleHypergraph_edges_iff.mp he₂.1).2.2.2
  obtain ⟨ex0, ex1, ex2⟩ := extract_triple_coord (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (L := L)
  rcases (show (y 0 = 1 ∧ y 1 = 1) ∨ (y 0 = 1 ∧ y 2 = 1) ∨ (y 1 = 1 ∧ y 2 = 1) by
      have := hy1 0; have := hy1 1; have := hy1 2; omega) with
    ⟨h0, h1y⟩ | ⟨h0, h2y⟩ | ⟨h1y, h2y⟩
  · obtain ⟨_, _, ha⟩ := ex0 (by simpa [h0] using hLy 0)
    obtain ⟨_, _, hb⟩ := ex1 (by simpa [h1y] using hLy 1)
    have ha1 := ha e₁ he₁.1 he₁.2; have ha2 := ha e₂ he₂.1 he₂.2
    have hb1 := hb e₁ he₁.1 he₁.2; have hb2 := hb e₂ he₂.1 he₂.2
    exact Prod.ext (ha1.trans ha2.symm)
      (Prod.ext (hb1.trans hb2.symm) (by rw [← h1, ha1, hb1, ← ha2, ← hb2, h2]))
  · obtain ⟨a, _, ha⟩ := ex0 (by simpa [h0] using hLy 0)
    obtain ⟨_, _, hc⟩ := ex2 (by simpa [h2y] using hLy 2)
    have ha1 := ha e₁ he₁.1 he₁.2; have ha2 := ha e₂ he₂.1 he₂.2
    have hc1 := hc e₁ he₁.1 he₁.2; have hc2 := hc e₂ he₂.1 he₂.2
    exact Prod.ext (ha1.trans ha2.symm) (Prod.ext (mul_left_cancel (a := a)
      ((by rw [← ha1, h1, hc1] : a * e₁.2.1 = _).trans
        (by rw [← ha2, h2, hc2] : a * e₂.2.1 = _).symm)) (hc1.trans hc2.symm))
  · obtain ⟨b, _, hb⟩ := ex1 (by simpa [h1y] using hLy 1)
    obtain ⟨_, _, hc⟩ := ex2 (by simpa [h2y] using hLy 2)
    have hb1 := hb e₁ he₁.1 he₁.2; have hb2 := hb e₂ he₂.1 he₂.2
    have hc1 := hc e₁ he₁.1 he₁.2; have hc2 := hc e₂ he₂.1 he₂.2
    exact Prod.ext (mul_right_cancel (b := b) ((by rw [← hb1, h1, hc1] : e₁.1 * b = _).trans
      (by rw [← hb2, h2, hc2] : e₂.1 * b = _).symm))
      (Prod.ext (hb1.trans hb2.symm) (hc1.trans hc2.symm))

private lemma mulTripleHypergraph_maxCodegree_single {G : Type*} [Group G] [DecidableEq G]
    (V₁ V₂ V₃ : Finset G) {y : Fin 3 → ℕ} :
    (y 0 = 1 → maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y ≤ #V₂) ∧
    (y 1 = 1 → maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y ≤ #V₁) ∧
    (y 2 = 1 →
      maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y ≤ min #V₁ #V₂) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;>
    rw [maxCodegree_le_iff] <;> intro L _ hLy <;> rw [codegree_def]
  · obtain ⟨_, _, ha⟩ := (extract_triple_coord (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (L := L)).1
      (by simpa [h0] using hLy 0)
    refine card_le_card_of_injOn (fun e ↦ e.2.1)
      (fun e he ↦ (mem_mulTripleHypergraph_edges_iff.mp (mem_filter.mp he).1).2.1)
      fun e₁ he₁ e₂ he₂ hmid ↦ ?_
    dsimp only at hmid; rw [mem_coe, mem_filter] at he₁ he₂
    have ha1 := ha e₁ he₁.1 he₁.2; have ha2 := ha e₂ he₂.1 he₂.2
    exact Prod.ext (ha1.trans ha2.symm) (Prod.ext hmid (by
      rw [← (mem_mulTripleHypergraph_edges_iff.mp he₁.1).2.2.2, ha1, hmid, ← ha2,
        (mem_mulTripleHypergraph_edges_iff.mp he₂.1).2.2.2]))
  · obtain ⟨_, _, hb⟩ := (extract_triple_coord (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (L := L)).2.1
      (by simpa [h1] using hLy 1)
    refine card_le_card_of_injOn (fun e ↦ e.1)
      (fun e he ↦ (mem_mulTripleHypergraph_edges_iff.mp (mem_filter.mp he).1).1)
      fun e₁ he₁ e₂ he₂ hfst ↦ ?_
    dsimp only at hfst; rw [mem_coe, mem_filter] at he₁ he₂
    have hb1 := hb e₁ he₁.1 he₁.2; have hb2 := hb e₂ he₂.1 he₂.2
    exact Prod.ext hfst (Prod.ext (hb1.trans hb2.symm) (by
      rw [← (mem_mulTripleHypergraph_edges_iff.mp he₁.1).2.2.2, hfst, hb1, ← hb2,
        (mem_mulTripleHypergraph_edges_iff.mp he₂.1).2.2.2]))
  · obtain ⟨_, _, hc⟩ := (extract_triple_coord (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (L := L)).2.2
      (by simpa [h2] using hLy 2)
    rw [le_min_iff]; refine ⟨card_le_card_of_injOn (fun e ↦ e.1)
      (fun e he ↦ (mem_mulTripleHypergraph_edges_iff.mp (mem_filter.mp he).1).1)
      fun e₁ he₁ e₂ he₂ hfst ↦ ?_, card_le_card_of_injOn (fun e ↦ e.2.1)
      (fun e he ↦ (mem_mulTripleHypergraph_edges_iff.mp (mem_filter.mp he).1).2.1)
      fun e₁ he₁ e₂ he₂ hmid ↦ ?_⟩
    · dsimp only at hfst; rw [mem_coe, mem_filter] at he₁ he₂
      have hc1 := hc e₁ he₁.1 he₁.2; have hc2 := hc e₂ he₂.1 he₂.2
      exact Prod.ext hfst (Prod.ext (mul_left_cancel (a := e₁.1) (by
        rw [(mem_mulTripleHypergraph_edges_iff.mp he₁.1).2.2.2, hc1, ← hc2,
          ← (mem_mulTripleHypergraph_edges_iff.mp he₂.1).2.2.2, hfst])) (hc1.trans hc2.symm))
    · dsimp only at hmid; rw [mem_coe, mem_filter] at he₁ he₂
      have hc1 := hc e₁ he₁.1 he₁.2; have hc2 := hc e₂ he₂.1 he₂.2
      exact Prod.ext (mul_right_cancel (b := e₁.2.1) (by
        rw [(mem_mulTripleHypergraph_edges_iff.mp he₁.1).2.2.2, hc1, ← hc2,
          ← (mem_mulTripleHypergraph_edges_iff.mp he₂.1).2.2.2, hmid]))
        (Prod.ext hmid (hc1.trans hc2.symm))

private lemma mulTripleHypergraph_deg_cond {G : Type*} [Group G] [DecidableEq G]
    (V₁ V₂ V₃ : Finset G) (m b q : ℕ) {R : ℝ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hm : 1 ≤ m) (hb1 : b ≤ #V₁) (hb2 : b ≤ #V₂) (hq_bsq : (q : ℝ) ≤ (b : ℝ) ^ 2)
    (hq_max : (q : ℝ) ≤ max (#V₁ : ℝ) (#V₂ : ℝ))
    (hedges : (#V₁ : ℝ) * (#V₂ : ℝ) ≤ R * (#(mulTripleHypergraph V₁ V₂ V₃).edges : ℝ))
    (y : Fin 3 → ℕ) (hy : ∀ i : Fin 3, y i ≤ topProfile 3 1 i) (hy0 : y ≠ 0) :
    (maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y : ℝ) ≤
      R * (∏ i : Fin 3, partWeight (tripleParts V₁ V₂ V₃) m i ^ y i)⁻¹ *
        (b : ℝ) ^ ((∑ i : Fin 3, y i) - 1) * (#(mulTripleHypergraph V₁ V₂ V₃).edges : ℝ) *
        (if ∃ hr : 0 < 3, 0 < y ⟨3 - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1) := by
  have hy1 : ∀ i : Fin 3, y i ≤ 1 := fun i ↦ by
    have hi := hy i; fin_cases i <;> simpa [topProfile_apply_of_lt, topProfile_apply_of_eq] using hi
  have hV1_pos : (0 : ℝ) < (#V₁ : ℝ) := by exact_mod_cast hb.trans hb1
  have hV2_pos : (0 : ℝ) < (#V₂ : ℝ) := by exact_mod_cast hb.trans hb2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set P := ∏ i : Fin 3, partWeight (tripleParts V₁ V₂ V₃) m i ^ y i
  have hP_eq : P = (#V₁ : ℝ) ^ y 0 * (#V₂ : ℝ) ^ y 1 * (m : ℝ) ^ y 2 := by
    dsimp only [P]; rw [Fin.prod_univ_three, partWeight_of_lt _ _ (by decide),
      card_tripleParts_zero, partWeight_of_lt _ _ (by decide), card_tripleParts_one,
      partWeight_of_eq _ _ rfl]
  have hP_pos : 0 < P := by rw [hP_eq]; positivity
  set tail := if ∃ hr : 0 < 3, 0 < y ⟨3 - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1
  have htail_nn : 0 ≤ tail := by dsimp only [tail]; split_ifs <;> positivity
  have htail0 : y 2 = 0 → tail = 1 := fun h2 ↦ by
    dsimp only [tail]; exact ite_eq_right_iff.mpr fun ⟨_, hp⟩ ↦ by simp [h2] at hp
  have htail1 : y 2 = 1 → tail = (m : ℝ) / q := fun h2 ↦ by
    dsimp only [tail]; exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨by decide, by simp [h2]⟩)
  have hmc2 : 2 ≤ y 0 + y 1 + y 2 →
      (maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y : ℝ) ≤ 1 :=
    fun h ↦ by exact_mod_cast mulTripleHypergraph_maxCodegree_ge_two V₁ V₂ V₃ hy1 h
  have hm_eq : (m : ℝ) = (q : ℝ) * ((m : ℝ) / q) := (mul_div_cancel₀ _ hq_pos.ne').symm
  have hmq_nn : 0 ≤ (m : ℝ) / q := div_nonneg hm_pos.le hq_pos.le
  have hV12_nn : 0 ≤ (#V₁ : ℝ) * (#V₂ : ℝ) := mul_nonneg hV1_pos.le hV2_pos.le
  have hscale : ∀ {x z : ℝ}, 0 ≤ x → (q : ℝ) ≤ z → x * (m : ℝ) ≤ x * z * ((m : ℝ) / q) :=
    fun hx hqz ↦ by
      conv_lhs => rw [hm_eq]
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqz hx) hmq_nn
  have hcore : (maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y : ℝ) * P ≤
      (#V₁ : ℝ) * (#V₂ : ℝ) * (b : ℝ) ^ (y 0 + y 1 + y 2 - 1) * tail := by
    have hqb1 : (q : ℝ) ≤ (b : ℝ) * (#V₁ : ℝ) :=
      hq_bsq.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb1) hb_pos.le)
    have hqb2 : (q : ℝ) ≤ (b : ℝ) * (#V₂ : ℝ) :=
      hq_bsq.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb2) hb_pos.le)
    rw [hP_eq]
    rcases (show y 0 = 0 ∨ y 0 = 1 by have := hy1 0; omega) with h0 | h0 <;>
      rcases (show y 1 = 0 ∨ y 1 = 1 by have := hy1 1; omega) with h1 | h1 <;>
      rcases (show y 2 = 0 ∨ y 2 = 1 by have := hy1 2; omega) with h2 | h2
    · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hy0
    · have hmc : (maxCodegree (mulTripleHypergraph V₁ V₂ V₃)
          (tripleParts V₁ V₂ V₃) y : ℝ) ≤ min (#V₁ : ℝ) (#V₂ : ℝ) := by
        exact_mod_cast (mulTripleHypergraph_maxCodegree_single V₁ V₂ V₃).2.2 h2
      have hmin_nn : 0 ≤ min (#V₁ : ℝ) (#V₂ : ℝ) := le_min hV1_pos.le hV2_pos.le
      have hmin : min (#V₁ : ℝ) (#V₂ : ℝ) * (q : ℝ) ≤ (#V₁ : ℝ) * (#V₂ : ℝ) :=
        (mul_le_mul_of_nonneg_left hq_max hmin_nn).trans_eq (min_mul_max _ _)
      rw [h0, h1, h2, htail1 h2]; simp only [pow_zero, pow_one, one_mul, Nat.sub_self, mul_one]
      exact (mul_le_mul_of_nonneg_right hmc hm_pos.le).trans
        ((hscale hmin_nn le_rfl).trans (mul_le_mul_of_nonneg_right hmin hmq_nn))
    · have hmc : (maxCodegree (mulTripleHypergraph V₁ V₂ V₃)
          (tripleParts V₁ V₂ V₃) y : ℝ) ≤ #V₁ := by
        exact_mod_cast (mulTripleHypergraph_maxCodegree_single V₁ V₂ V₃).2.1 h1
      rw [h0, h1, h2, htail0 h2]; simp only [pow_zero, pow_one, one_mul, mul_one, Nat.sub_self]
      exact mul_le_mul_of_nonneg_right hmc hV2_pos.le
    · rw [h0, h1, h2, htail1 h2]; simp only [pow_zero, pow_one, one_mul]
      exact (mul_le_mul_of_nonneg_right (hmc2 (by omega)) (mul_nonneg hV2_pos.le hm_pos.le)).trans
        (by rw [one_mul]; exact (hscale hV2_pos.le hqb1).trans_eq (by ring))
    · have hmc : (maxCodegree (mulTripleHypergraph V₁ V₂ V₃)
          (tripleParts V₁ V₂ V₃) y : ℝ) ≤ #V₂ := by
        exact_mod_cast (mulTripleHypergraph_maxCodegree_single V₁ V₂ V₃).1 h0
      rw [h0, h1, h2, htail0 h2]; simp only [pow_zero, pow_one, mul_one, Nat.sub_self]
      exact (mul_le_mul_of_nonneg_right hmc hV1_pos.le).trans_eq (mul_comm _ _)
    · rw [h0, h1, h2, htail1 h2]; simp only [pow_zero, pow_one, mul_one]
      exact (mul_le_mul_of_nonneg_right (hmc2 (by omega)) (mul_nonneg hV1_pos.le hm_pos.le)).trans
        (by rw [one_mul]; exact (hscale hV1_pos.le hqb2).trans_eq (by ring))
    · rw [h0, h1, h2, htail0 h2]
      simp only [pow_zero, pow_one, mul_one, show (1 + 1 + 0 - 1 : ℕ) = 1 by rfl]
      exact (mul_le_mul_of_nonneg_right (hmc2 (by omega)) hV12_nn).trans
        (by rw [one_mul]; exact le_mul_of_one_le_right hV12_nn (by exact_mod_cast hb))
    · rw [h0, h1, h2, htail1 h2]; simp only [pow_one]
      exact (mul_le_mul_of_nonneg_right (hmc2 (by omega)) (mul_nonneg hV12_nn hm_pos.le)).trans
        (by rw [one_mul]; exact hscale hV12_nn hq_bsq)
  rw [Fin.sum_univ_three]
  calc (maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y : ℝ)
      = ((maxCodegree (mulTripleHypergraph V₁ V₂ V₃) (tripleParts V₁ V₂ V₃) y : ℝ) * P) * P⁻¹ :=
        (mul_inv_cancel_right₀ hP_pos.ne' _).symm
    _ ≤ ((#V₁ : ℝ) * (#V₂ : ℝ) * (b : ℝ) ^ (y 0 + y 1 + y 2 - 1) * tail) * P⁻¹ :=
        mul_le_mul_of_nonneg_right hcore (inv_nonneg.mpr hP_pos.le)
    _ ≤ (R * (#(mulTripleHypergraph V₁ V₂ V₃).edges : ℝ) *
          (b : ℝ) ^ (y 0 + y 1 + y 2 - 1) * tail) * P⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hedges
          (pow_nonneg hb_pos.le _)) htail_nn) (inv_nonneg.mpr hP_pos.le)
    _ = R * P⁻¹ * (b : ℝ) ^ (y 0 + y 1 + y 2 - 1) *
          (#(mulTripleHypergraph V₁ V₂ V₃).edges : ℝ) * tail := by ring

end Helpers

/-! ### Container tree predicate, step, and depth bound -/

/-- Leaf stopping predicate for the recursive container tree (`main.tex:235-239`). -/
def containerIsLeaf {G : Type*} [Mul G] [DecidableEq G]
    (F₁ F₂ : Finset G) (ε : ℝ) (n s₁ s₂ m : ℕ) (T : Finset G × Finset G × Finset G) : Prop :=
  #T.1 < s₁ ∨ #T.2.1 < s₂ ∨ max (#T.1 : ℝ) (#T.2.1 : ℝ) < (m : ℝ) / Real.log (n : ℝ) ∨
    #T.2.2 + m < #(F₁ * F₂) ∨
    (#(mulTripleHypergraph T.1 T.2.1 T.2.2).edges : ℝ) < ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ)

/-- Equational lemma unfolding `containerIsLeaf`. -/
lemma containerIsLeaf_def {G : Type*} [Mul G] [DecidableEq G]
    (F₁ F₂ : Finset G) (ε : ℝ) (n s₁ s₂ m : ℕ) (T : Finset G × Finset G × Finset G) :
    containerIsLeaf F₁ F₂ ε n s₁ s₂ m T =
      (#T.1 < s₁ ∨ #T.2.1 < s₂ ∨ max (#T.1 : ℝ) (#T.2.1 : ℝ) < (m : ℝ) / Real.log (n : ℝ) ∨
        #T.2.2 + m < #(F₁ * F₂) ∨ (#(mulTripleHypergraph T.1 T.2.1 T.2.2).edges : ℝ) <
          ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ)) := by rfl

/-- Simplification equivalence for `containerIsLeaf`. -/
@[simp]
lemma containerIsLeaf_iff {G : Type*} [Mul G] [DecidableEq G]
    {F₁ F₂ : Finset G} {ε : ℝ} {n s₁ s₂ m : ℕ} {T : Finset G × Finset G × Finset G} :
    containerIsLeaf F₁ F₂ ε n s₁ s₂ m T ↔
      #T.1 < s₁ ∨ #T.2.1 < s₂ ∨ max (#T.1 : ℝ) (#T.2.1 : ℝ) < (m : ℝ) / Real.log (n : ℝ) ∨
        #T.2.2 + m < #(F₁ * F₂) ∨ (#(mulTripleHypergraph T.1 T.2.1 T.2.2).edges : ℝ) <
          ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ) := by rfl

private lemma exists_mulTriple_containers {G : Type*} [Group G] [DecidableEq G]
    {F₁ F₂ : Finset G} {ε : ℝ} {n s₁ s₂ m : ℕ} (hε : 0 < ε) (hn : 3 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ)) (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m)
    (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ)) (hF₁ : #F₁ = n) (hF₂ : #F₂ = n)
    {T : Finset G × Finset G × Finset G} (hT₁ : T.1 ⊆ F₁) (hT₂ : T.2.1 ⊆ F₂)
    (hT₃ : T.2.2 ⊆ F₁ * F₂) (hnl : ¬ containerIsLeaf F₁ F₂ ε n s₁ s₂ m T) :
    let q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; let b := ⌈Real.sqrt (q : ℝ)⌉₊
    let δ := (2 : ℝ)⁻¹ ^ 15 * ε ^ 2
    ∃ 𝒞 : Finset (Finset G × Finset G × Finset G),
      (#𝒞 ≤ if b = 1 then n ^ 5 else n ^ (4 * b)) ∧
      (∀ C ∈ 𝒞, C.1 ⊆ T.1 ∧ C.2.1 ⊆ T.2.1 ∧ C.2.2 ⊆ T.2.2 ∧
        ((#C.1 : ℝ) ≤ (1 - δ) * (#T.1 : ℝ) ∨ (#C.2.1 : ℝ) ≤ (1 - δ) * (#T.2.1 : ℝ) ∨
          (#C.2.2 : ℝ) ≤ (#T.2.2 : ℝ) - δ * (q : ℝ))) ∧
      (∀ ⦃X₁ X₂ : Finset G⦄, X₁ ⊆ T.1 → #X₁ = s₁ → X₂ ⊆ T.2.1 → #X₂ = s₂ → #(X₁ * X₂) ≤ m →
        ∃ C ∈ 𝒞, X₁ ⊆ C.1 ∧ X₂ ⊆ C.2.1 ∧ T.2.2 \ (X₁ * X₂) ⊆ C.2.2) := by
  classical
  obtain ⟨_, hs₁_ge, hs₂_ge, _, hq_ge, _, hq_le_div, _, hb_ge, hb_le, hq_le_bsq⟩ :=
    params_bounds hn hlog hsm hm_ub
  set q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; set b := ⌈Real.sqrt (q : ℝ)⌉₊
  set R : ℝ := ε⁻¹ ^ 2; set H := mulTripleHypergraph T.1 T.2.1 T.2.2
  set parts := tripleParts T.1 T.2.1 T.2.2
  simp only [containerIsLeaf_iff, not_or, not_lt] at hnl
  obtain ⟨hs1_T, hs2_T, hmax_T, _, hedges_T⟩ := hnl
  have hR : 0 < R := by positivity
  have hparts_b : ∀ i : Fin 3, i.val + 1 < 3 → b ≤ #(parts i) := fun i hi ↦ by
    dsimp only [parts]; fin_cases i
    · change b ≤ #(tripleParts T.1 T.2.1 T.2.2 0)
      rw [card_tripleParts_zero]; exact hb_le.trans hs1_T
    · change b ≤ #(tripleParts T.1 T.2.1 T.2.2 1)
      rw [card_tripleParts_one]; exact hb_le.trans (hs.trans hs2_T)
    · exact absurd hi (by decide)
  have hHne : H.edges.Nonempty := Finset.card_pos.mp (by
    have h1 : (0 : ℝ) < (#T.1 : ℝ) := by exact_mod_cast hs₁_ge.trans hs1_T
    have h2 : (0 : ℝ) < (#T.2.1 : ℝ) := by
      exact_mod_cast (by omega : 0 < 2).trans_le (hs₂_ge.trans hs2_T)
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ))
      hedges_T)
  have hbdd : IsPartiteBounded H parts (topProfile 3 1) :=
    (isPartiteBounded_mulTripleHypergraph T.1 T.2.1 T.2.2).mono fun i ↦ by
      fin_cases i <;> simp [topProfile_apply_of_lt, topProfile_apply_of_eq]
  have hR_edges : (#T.1 : ℝ) * (#T.2.1 : ℝ) ≤ R * (#H.edges : ℝ) := by
    simpa [R, mul_assoc, mul_left_comm, mul_comm, hε.ne'] using
      mul_le_mul_of_nonneg_left hedges_T hR.le
  have hdeg := mulTripleHypergraph_deg_cond T.1 T.2.1 T.2.2 m b q hb_ge hq_ge (by omega)
    (hb_le.trans hs1_T) (hb_le.trans (hs.trans hs2_T)) hq_le_bsq (hq_le_div.trans hmax_T) hR_edges
  obtain ⟨𝒮, f, g, hS, hg, hcov, hshrink, _⟩ :=
    thm_container_unit_last (r := 3) (r₀ := 1) le_rfl hR H parts m b q hb_ge hq_ge hparts_b
      (hb_le.trans (hs.trans hsm)) hHne hbdd hdeg
  let 𝒮_good := 𝒮.filter (fun S ↦ ∀ i : Fin 3, f S i ⊆ parts i)
  let proj : (Fin 3 → Finset (Fin 3 × G)) → Finset G × Finset G × Finset G :=
    fun S ↦ ((f S 0).image Prod.snd, (f S 1).image Prod.snd, (f S 2).image Prod.snd)
  refine ⟨𝒮_good.image proj, ?_, ?_, ?_⟩
  · let B : Fin 3 → Finset (Finset (Fin 3 × G)) :=
      fun i ↦ (parts i).powerset.filter (fun U ↦ #U ≤ b)
    have h𝒮_inj : #𝒮 ≤ #(B 0 ×ˢ B 1 ×ˢ B 2) := card_le_card_of_injOn (fun S ↦ (S 0, S 1, S 2))
      (fun S hSm ↦ by
        have hSm' := hS S hSm; simp only [mem_coe, mem_product, B, mem_filter, mem_powerset]
        exact ⟨hSm' 0, hSm' 1, hSm' 2⟩)
      (fun _ _ _ _ hEq ↦ funext fun i ↦ by
        fin_cases i <;> first | exact congrArg Prod.fst hEq |
          exact congrArg (fun p ↦ p.2.1) hEq | exact congrArg (fun p ↦ p.2.2) hEq)
    have hB0 := card_powerset_filter_le (parts 0) (M := n)
      (by dsimp only [parts]; rw [card_tripleParts_zero, ← hF₁]; exact card_le_card hT₁) hn hb_ge
    have hB1 := card_powerset_filter_le (parts 1) (M := n)
      (by dsimp only [parts]; rw [card_tripleParts_one, ← hF₂]; exact card_le_card hT₂) hn hb_ge
    have hB2 := card_powerset_filter_le (parts 2) (M := n ^ 2) (by
      dsimp only [parts]; rw [card_tripleParts_two]
      exact (card_le_card hT₃).trans (card_mul_le.trans (by rw [hF₁, hF₂, sq])))
      (by nlinarith) hb_ge
    calc #(𝒮_good.image proj) ≤ #𝒮 := card_image_le.trans (card_filter_le _ _)
      _ ≤ #(B 0) * (#(B 1) * #(B 2)) := h𝒮_inj.trans (by rw [card_product, card_product])
      _ ≤ _ := by
          split_ifs with hb1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb1 h] at hB0 hB1 hB2
            exact (Nat.mul_le_mul hB0 (Nat.mul_le_mul hB1 hB2)).trans
              (by simpa [mul_assoc] using one_add_sq_mul_sq_add_one_le_pow_five hn)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb1] at hB0 hB1 hB2
            calc #(B 0) * (#(B 1) * #(B 2)) ≤ n ^ b * (n ^ b * (n ^ 2) ^ b) := by gcongr
              _ = n ^ (4 * b) := by ring
  · intro C hC; rw [mem_image] at hC; rcases hC with ⟨S, hSm, rfl⟩
    rw [mem_filter] at hSm; obtain ⟨hSmem, hfsub⟩ := hSm
    have hcard_eq : ∀ i : Fin 3, #((f S i).image Prod.snd) = #(f S i) := fun i ↦
      card_image_of_injOn fun x hx y hy hxy ↦
        Prod.ext ((fst_eq_of_mem_tripleParts (hfsub i hx)).trans
          (fst_eq_of_mem_tripleParts (hfsub i hy)).symm) hxy
    have hsub : ∀ i : Fin 3, ∀ x ∈ (f S i).image Prod.snd, (i, x) ∈ parts i := fun i x hx ↦ by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (fst_eq_of_mem_tripleParts (hfsub i hp)).symm ▸ hfsub i hp
    refine ⟨fun x hx ↦ by simpa [parts] using hsub 0 x hx,
      fun x hx ↦ by simpa [parts] using hsub 1 x hx,
      fun x hx ↦ by simpa [parts] using hsub 2 x hx, ?_⟩
    rcases hshrink S hSmem with ⟨i, hi, hle⟩ | ⟨_, hle⟩
    · dsimp only [parts, R] at hle; fin_cases i
      · left; change (#((f S 0).image Prod.snd) : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ 15 * ε ^ 2) * (#T.1 : ℝ)
        change (#(f S 0) : ℝ) ≤
          (1 - (2 : ℝ)⁻¹ ^ 15 * (ε⁻¹ ^ 2)⁻¹) * (#(tripleParts T.1 T.2.1 T.2.2 0) : ℝ) at hle
        rw [hcard_eq 0]; rw [card_tripleParts_zero] at hle; simpa using hle
      · right; left; change (#((f S 1).image Prod.snd) : ℝ) ≤
          (1 - (2 : ℝ)⁻¹ ^ 15 * ε ^ 2) * (#T.2.1 : ℝ)
        change (#(f S 1) : ℝ) ≤
          (1 - (2 : ℝ)⁻¹ ^ 15 * (ε⁻¹ ^ 2)⁻¹) * (#(tripleParts T.1 T.2.1 T.2.2 1) : ℝ) at hle
        rw [hcard_eq 1]; rw [card_tripleParts_one] at hle; simpa using hle
      · exact absurd hi (by decide)
    · right; right; dsimp only [parts, R] at hle
      change (#((f S 2).image Prod.snd) : ℝ) ≤ (#T.2.2 : ℝ) - (2 : ℝ)⁻¹ ^ 15 * ε ^ 2 * (q : ℝ)
      change (#(f S 2) : ℝ) ≤
        (#(tripleParts T.1 T.2.1 T.2.2 2) : ℝ) - (2 : ℝ)⁻¹ ^ 15 * (ε⁻¹ ^ 2)⁻¹ * (q : ℝ) at hle
      rw [hcard_eq 2]; rw [card_tripleParts_two] at hle; simpa using hle
  · intro X₁ X₂ hX₁ _ hX₂ _ hprod_le
    let I : Finset (Fin 3 × G) := X₁.image (fun x ↦ (0, x)) ∪ X₂.image (fun x ↦ (1, x)) ∪
      (T.2.2 \ (X₁ * X₂)).image (fun x ↦ (2, x))
    have hI_iff : ∀ {i : Fin 3} {x : G}, (i, x) ∈ I ↔
        (i = 0 ∧ x ∈ X₁) ∨ (i = 1 ∧ x ∈ X₂) ∨ (i = 2 ∧ x ∈ T.2.2 \ (X₁ * X₂)) := by
      intro i x; simp only [I, mem_union, mem_image, Prod.mk.injEq]; refine ⟨?_, ?_⟩
      · rintro ((⟨a, ha, h0, rfl⟩ | ⟨b, hb, h1, rfl⟩) | ⟨c, hc, h2, rfl⟩)
        · exact Or.inl ⟨h0.symm, ha⟩
        · exact Or.inr (Or.inl ⟨h1.symm, hb⟩)
        · exact Or.inr (Or.inr ⟨h2.symm, hc⟩)
      · rintro (⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, hc⟩)
        · exact Or.inl (Or.inl ⟨x, ha, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨x, hb, rfl, rfl⟩)
        · exact Or.inr ⟨x, hc, rfl, rfl⟩
    have hI_verts : I ⊆ H.verts := fun ⟨i, x⟩ hu ↦ by
      rw [mulTripleHypergraph_verts, mem_biUnion]
      rcases hI_iff.mp hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨0, mem_univ 0, by simpa using hX₁ h⟩
      · exact ⟨1, mem_univ 1, by simpa using hX₂ h⟩
      · exact ⟨2, mem_univ 2, by simpa using (mem_sdiff.mp h).1⟩
    have hI_indep : IsIndepSet H I := by
      rw [isIndepSet_iff]; refine ⟨hI_verts, fun e he hsub ↦ ?_⟩
      rw [mulTripleHypergraph_inc_of_mem he] at hsub
      have ha : e.1 ∈ X₁ := by
        rcases (hI_iff (i := 0) (x := e.1)).mp (hsub (by simp)) with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact h
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      have hb : e.2.1 ∈ X₂ := by
        rcases (hI_iff (i := 1) (x := e.2.1)).mp (hsub (by simp)) with ⟨h1, _⟩ | ⟨_, h⟩ | ⟨h1, _⟩
        · exact absurd h1 (by decide)
        · exact h
        · exact absurd h1 (by decide)
      have hc : e.2.2 ∈ T.2.2 \ (X₁ * X₂) := by
        rcases (hI_iff (i := 2) (x := e.2.2)).mp (hsub (by simp)) with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, h⟩
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · exact h
      exact (mem_sdiff.mp hc).2
        ((mem_mulTripleHypergraph_edges_iff.mp he).2.2.2 ▸ mul_mem_mul ha hb)
    have hI_mem : I ∈ indepSetsLastBounded H parts m := by
      rw [mem_indepSetsLastBounded_succ_iff]; refine ⟨hI_indep, ?_⟩
      change #(tripleParts T.1 T.2.1 T.2.2 2) ≤ #(I ∩ tripleParts T.1 T.2.1 T.2.2 2) + m
      have hsub_inter : (T.2.2 \ (X₁ * X₂)).image (fun x ↦ ((2 : Fin 3), x)) ⊆
          I ∩ tripleParts T.1 T.2.1 T.2.2 2 := fun u hu ↦ by
        rcases mem_image.mp hu with ⟨c, hc, rfl⟩
        exact mem_inter.mpr ⟨hI_iff.mpr (Or.inr (Or.inr ⟨rfl, hc⟩)),
          by simpa using (mem_sdiff.mp hc).1⟩
      have hcard_sdiff :
          #((T.2.2 \ (X₁ * X₂)).image (fun x ↦ ((2 : Fin 3), x))) = #(T.2.2 \ (X₁ * X₂)) :=
        card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      rw [card_tripleParts_two]; have hpart := card_sdiff_add_card_inter T.2.2 (X₁ * X₂)
      have hinter : #(T.2.2 ∩ (X₁ * X₂)) ≤ m := (card_le_card inter_subset_right).trans hprod_le
      have hle_sdiff : #(T.2.2 \ (X₁ * X₂)) ≤ #(I ∩ tripleParts T.1 T.2.1 T.2.2 2) :=
        hcard_sdiff.symm.trans_le (card_le_card hsub_inter)
      omega
    refine ⟨proj (g I),
      mem_image_of_mem _ (mem_filter.mpr ⟨hg I hI_mem, fun i ↦ (hcov I hI_mem i).1⟩), ?_, ?_, ?_⟩
    · exact fun x hx ↦ mem_image.mpr ⟨(0, x), (hcov I hI_mem 0).2 (mem_inter.mpr
        ⟨hI_iff.mpr (Or.inl ⟨rfl, hx⟩), by simpa [parts] using hX₁ hx⟩), rfl⟩
    · exact fun x hx ↦ mem_image.mpr ⟨(1, x), (hcov I hI_mem 1).2 (mem_inter.mpr
        ⟨hI_iff.mpr (Or.inr (Or.inl ⟨rfl, hx⟩)), by simpa [parts] using hX₂ hx⟩), rfl⟩
    · exact fun x hx ↦ mem_image.mpr ⟨(2, x), (hcov I hI_mem 2).2 (mem_inter.mpr
        ⟨hI_iff.mpr (Or.inr (Or.inr ⟨rfl, hx⟩)),
         by simpa [parts] using (mem_sdiff.mp hx).1⟩), rfl⟩

/-- Single step of the recursive container tree: leaves stay fixed, while non-leaves branch into
children from `thm_container_unit_last`. -/
noncomputable def containerStep {G : Type*} [Group G] [DecidableEq G]
    (F₁ F₂ : Finset G) (ε : ℝ) (n s₁ s₂ m : ℕ)
    (T : Finset G × Finset G × Finset G) : Finset (Finset G × Finset G × Finset G) :=
  @dite _ (0 < ε ∧ ε < 1 ∧ 3 ≤ n ∧ Real.log (n : ℝ) ≤ (s₂ : ℝ) ∧ s₁ ≤ s₂ ∧ s₂ ≤ m ∧
      (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) ∧ #F₁ = n ∧ #F₂ = n ∧
      T.1 ⊆ F₁ ∧ T.2.1 ⊆ F₂ ∧ T.2.2 ⊆ F₁ * F₂ ∧ ¬ containerIsLeaf F₁ F₂ ε n s₁ s₂ m T)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_mulTriple_containers h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.2.2.2))
    (fun _ ↦ {T})

/-- A leaf node remains a singleton under `containerStep`. -/
lemma containerStep_of_isLeaf {G : Type*} [Group G] [DecidableEq G]
    {F₁ F₂ : Finset G} {ε : ℝ} {n s₁ s₂ m : ℕ}
    {T : Finset G × Finset G × Finset G} (hleaf : containerIsLeaf F₁ F₂ ε n s₁ s₂ m T) :
    containerStep F₁ F₂ ε n s₁ s₂ m T = {T} := by
  rw [containerStep]
  exact @dite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ False.elim (h.2.2.2.2.2.2.2.2.2.2.2.2 hleaf)

/-- Nodes at depth `k` of the recursive container tree rooted at `(F₁, F₂, F₁ * F₂)`. -/
noncomputable def containerTreeAt {G : Type*} [Group G] [DecidableEq G]
    (F₁ F₂ : Finset G) (ε : ℝ) (n s₁ s₂ m : ℕ) :
    ℕ → Finset (Finset G × Finset G × Finset G)
  | 0 => {(F₁, F₂, F₁ * F₂)}
  | k + 1 => (containerTreeAt F₁ F₂ ε n s₁ s₂ m k).biUnion (containerStep F₁ F₂ ε n s₁ s₂ m)

/-- Base equation for `containerTreeAt` at depth `0`. -/
@[simp]
lemma containerTreeAt_zero {G : Type*} [Group G] [DecidableEq G]
    (F₁ F₂ : Finset G) (ε : ℝ) (n s₁ s₂ m : ℕ) :
    containerTreeAt F₁ F₂ ε n s₁ s₂ m 0 = {(F₁, F₂, F₁ * F₂)} := by rfl

/-- Step equation for `containerTreeAt` at depth `k + 1`. -/
@[simp]
lemma containerTreeAt_succ {G : Type*} [Group G] [DecidableEq G]
    (F₁ F₂ : Finset G) (ε : ℝ) (n s₁ s₂ m k : ℕ) :
    containerTreeAt F₁ F₂ ε n s₁ s₂ m (k + 1) =
      (containerTreeAt F₁ F₂ ε n s₁ s₂ m k).biUnion (containerStep F₁ F₂ ε n s₁ s₂ m) := by rfl

private lemma containerStep_spec {G : Type*} [Group G] [DecidableEq G]
    {F₁ F₂ : Finset G} {ε : ℝ} {n s₁ s₂ m : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hn : 3 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ)) (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m)
    (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ)) (hF₁ : #F₁ = n) (hF₂ : #F₂ = n)
    {T : Finset G × Finset G × Finset G} (hT₁ : T.1 ⊆ F₁) (hT₂ : T.2.1 ⊆ F₂)
    (hT₃ : T.2.2 ⊆ F₁ * F₂) (hnl : ¬ containerIsLeaf F₁ F₂ ε n s₁ s₂ m T) :
    let q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; let b := ⌈Real.sqrt (q : ℝ)⌉₊
    let δ := (2 : ℝ)⁻¹ ^ 15 * ε ^ 2
    (#(containerStep F₁ F₂ ε n s₁ s₂ m T) ≤ if b = 1 then n ^ 5 else n ^ (4 * b)) ∧
    (∀ C ∈ containerStep F₁ F₂ ε n s₁ s₂ m T, C.1 ⊆ T.1 ∧ C.2.1 ⊆ T.2.1 ∧ C.2.2 ⊆ T.2.2 ∧
      ((#C.1 : ℝ) ≤ (1 - δ) * (#T.1 : ℝ) ∨ (#C.2.1 : ℝ) ≤ (1 - δ) * (#T.2.1 : ℝ) ∨
        (#C.2.2 : ℝ) ≤ (#T.2.2 : ℝ) - δ * (q : ℝ))) ∧
    (∀ ⦃X₁ X₂ : Finset G⦄, X₁ ⊆ T.1 → #X₁ = s₁ → X₂ ⊆ T.2.1 → #X₂ = s₂ → #(X₁ * X₂) ≤ m →
      ∃ C ∈ containerStep F₁ F₂ ε n s₁ s₂ m T,
        X₁ ⊆ C.1 ∧ X₂ ⊆ C.2.1 ∧ T.2.2 \ (X₁ * X₂) ⊆ C.2.2) := by
  have hcond : 0 < ε ∧ ε < 1 ∧ 3 ≤ n ∧ Real.log (n : ℝ) ≤ (s₂ : ℝ) ∧ s₁ ≤ s₂ ∧ s₂ ≤ m ∧
      (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) ∧ #F₁ = n ∧ #F₂ = n ∧
      T.1 ⊆ F₁ ∧ T.2.1 ⊆ F₂ ∧ T.2.2 ⊆ F₁ * F₂ ∧ ¬ containerIsLeaf F₁ F₂ ε n s₁ s₂ m T :=
    ⟨hε, hε1, hn, hlog, hs, hsm, hm_ub, hF₁, hF₂, hT₁, hT₂, hT₃, hnl⟩
  have hstep : containerStep F₁ F₂ ε n s₁ s₂ m T = Classical.choose
      (exists_mulTriple_containers hε hn hlog hs hsm hm_ub hF₁ hF₂ hT₁ hT₂ hT₃ hnl) := by
    rw [containerStep]
    exact @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hcond)
  rw [hstep]
  exact Classical.choose_spec
    (exists_mulTriple_containers hε hn hlog hs hsm hm_ub hF₁ hF₂ hT₁ hT₂ hT₃ hnl)

private lemma containerTreeAt_invariants {G : Type*} [Group G] [DecidableEq G]
    {F₁ F₂ : Finset G} {ε : ℝ} {n s₁ s₂ m : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hn : 3 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ)) (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m)
    (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ)) (hF₁ : #F₁ = n) (hF₂ : #F₂ = n)
    (k : ℕ) :
    let q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; let b := ⌈Real.sqrt (q : ℝ)⌉₊
    let M := if b = 1 then n ^ 5 else n ^ (4 * b); let δ := (2 : ℝ)⁻¹ ^ 15 * ε ^ 2
    (#(containerTreeAt F₁ F₂ ε n s₁ s₂ m k) ≤ M ^ k) ∧
    (∀ T ∈ containerTreeAt F₁ F₂ ε n s₁ s₂ m k, T.1 ⊆ F₁ ∧ T.2.1 ⊆ F₂ ∧ T.2.2 ⊆ F₁ * F₂ ∧
      (¬ containerIsLeaf F₁ F₂ ε n s₁ s₂ m T → ∃ c₁ c₂ c₃ : ℕ, c₁ + c₂ + c₃ = k ∧
        (#T.1 : ℝ) ≤ (1 - δ) ^ c₁ * (n : ℝ) ∧ (#T.2.1 : ℝ) ≤ (1 - δ) ^ c₂ * (n : ℝ) ∧
        (#T.2.2 : ℝ) ≤ (#(F₁ * F₂) : ℝ) - (c₃ : ℝ) * δ * (q : ℝ))) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun T hT ↦ ?_⟩
    rw [containerTreeAt_zero, mem_singleton] at hT; subst hT
    exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ ↦ ⟨0, 0, 0, rfl, by simp [hF₁, hF₂]⟩⟩
  | succ k ih =>
    rcases ih with ⟨hcard_k, hmem_k⟩
    set q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; set b := ⌈Real.sqrt (q : ℝ)⌉₊
    set M := if b = 1 then n ^ 5 else n ^ (4 * b); set δ := (2 : ℝ)⁻¹ ^ 15 * ε ^ 2
    have hM_ge : 1 ≤ M := by dsimp only [M]; split_ifs <;> exact Nat.one_le_pow _ _ (by omega)
    have hstep_card : ∀ T ∈ containerTreeAt F₁ F₂ ε n s₁ s₂ m k,
        #(containerStep F₁ F₂ ε n s₁ s₂ m T) ≤ M := fun T hT ↦ by
      by_cases hleaf : containerIsLeaf F₁ F₂ ε n s₁ s₂ m T
      · rw [containerStep_of_isLeaf hleaf, card_singleton]; exact hM_ge
      · exact (containerStep_spec hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂
          (hmem_k T hT).1 (hmem_k T hT).2.1 (hmem_k T hT).2.2.1 hleaf).1
    refine ⟨?_, fun C hC ↦ ?_⟩
    · rw [containerTreeAt_succ]
      exact card_biUnion_le.trans ((sum_le_sum hstep_card).trans (by
        rw [sum_const, smul_eq_mul]
        exact (Nat.mul_le_mul_right M hcard_k).trans_eq (pow_succ M k).symm))
    · rw [containerTreeAt_succ, mem_biUnion] at hC; rcases hC with ⟨T, hT, hCT⟩
      obtain ⟨hT₁, hT₂, hT₃, hT_shrink⟩ := hmem_k T hT
      by_cases hleaf : containerIsLeaf F₁ F₂ ε n s₁ s₂ m T
      · rw [containerStep_of_isLeaf hleaf, mem_singleton] at hCT; subst hCT
        exact ⟨hT₁, hT₂, hT₃, fun hnl ↦ False.elim (hnl hleaf)⟩
      · obtain ⟨_, hchild, _⟩ :=
          containerStep_spec hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ hT₁ hT₂ hT₃ hleaf
        obtain ⟨hC₁, hC₂, hC₃, hsh⟩ := hchild C hCT
        refine ⟨hC₁.trans hT₁, hC₂.trans hT₂, hC₃.trans hT₃, fun _ ↦ ?_⟩
        obtain ⟨c₁, c₂, c₃, hsum, h1, h2, h3⟩ := hT_shrink hleaf
        have h1d_nn : 0 ≤ 1 - δ := by
          have : ε ^ 2 < 1 := by nlinarith
          dsimp only [δ]; linarith
        have hc1_le : (#C.1 : ℝ) ≤ (1 - δ) ^ c₁ * (n : ℝ) :=
          (Nat.cast_le.mpr (card_le_card hC₁)).trans h1
        have hc2_le : (#C.2.1 : ℝ) ≤ (1 - δ) ^ c₂ * (n : ℝ) :=
          (Nat.cast_le.mpr (card_le_card hC₂)).trans h2
        have hc3_le : (#C.2.2 : ℝ) ≤ (#(F₁ * F₂) : ℝ) - (c₃ : ℝ) * δ * (q : ℝ) :=
          (Nat.cast_le.mpr (card_le_card hC₃)).trans h3
        rcases hsh with hsh1 | hsh2 | hsh3
        · exact ⟨c₁ + 1, c₂, c₃, by omega, hsh1.trans
            ((mul_le_mul_of_nonneg_left h1 h1d_nn).trans_eq (by rw [pow_succ']; ring)),
            hc2_le, hc3_le⟩
        · exact ⟨c₁, c₂ + 1, c₃, by omega, hc1_le, hsh2.trans
            ((mul_le_mul_of_nonneg_left h2 h1d_nn).trans_eq (by rw [pow_succ']; ring)), hc3_le⟩
        · refine ⟨c₁, c₂, c₃ + 1, by omega, hc1_le, hc2_le, ?_⟩
          dsimp only [δ, q] at h3 ⊢; push_cast; linarith

private lemma containerTreeAt_covering {G : Type*} [Group G] [DecidableEq G]
    {F₁ F₂ : Finset G} {ε : ℝ} {n s₁ s₂ m : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hn : 3 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ)) (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m)
    (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ)) (hF₁ : #F₁ = n) (hF₂ : #F₂ = n)
    {X₁ X₂ : Finset G} (hX₁ : X₁ ⊆ F₁) (hsX₁ : #X₁ = s₁) (hX₂ : X₂ ⊆ F₂) (hsX₂ : #X₂ = s₂)
    (hprod : #(X₁ * X₂) ≤ m) (k : ℕ) :
    ∃ T ∈ containerTreeAt F₁ F₂ ε n s₁ s₂ m k,
      X₁ ⊆ T.1 ∧ X₂ ⊆ T.2.1 ∧ (F₁ * F₂) \ (X₁ * X₂) ⊆ T.2.2 := by
  induction k with
  | zero => exact ⟨(F₁, F₂, F₁ * F₂), by simp, hX₁, hX₂, sdiff_subset⟩
  | succ k ih =>
    rcases ih with ⟨T, hT, hT1, hT2, hT3⟩
    by_cases hleaf : containerIsLeaf F₁ F₂ ε n s₁ s₂ m T
    · refine ⟨T, ?_, hT1, hT2, hT3⟩; rw [containerTreeAt_succ, mem_biUnion]
      exact ⟨T, hT, by rw [containerStep_of_isLeaf hleaf, mem_singleton]⟩
    · obtain ⟨hsub1, hsub2, hsub3, _⟩ :=
        (containerTreeAt_invariants hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ k).2 T hT
      obtain ⟨C, hCT, hC1, hC2, hC3⟩ := (containerStep_spec hε hε1 hn hlog hs hsm hm_ub
        hF₁ hF₂ hsub1 hsub2 hsub3 hleaf).2.2 hT1 hsX₁ hT2 hsX₂ hprod
      refine ⟨C, ?_, hC1, hC2, fun x hx ↦ hC3 (mem_sdiff.mpr ⟨hT3 hx, (mem_sdiff.mp hx).2⟩)⟩
      rw [containerTreeAt_succ, mem_biUnion]; exact ⟨T, hT, hCT⟩

/-- Tree-depth bound (`claim:treedepth`, `main.tex:275-282`): every node at depth
`k ≥ ⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log n⌋₊ + 3` is a leaf. -/
theorem claim_treedepth {G : Type*} [Group G] [DecidableEq G]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {n s₁ s₂ m : ℕ}
    (hn : 3 ≤ n) (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ)) (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m)
    (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ)) {F₁ F₂ : Finset G}
    (hF₁ : #F₁ = n) (hF₂ : #F₂ = n) {k : ℕ} (hk : ⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ + 3 ≤ k)
    {T : Finset G × Finset G × Finset G} (hT : T ∈ containerTreeAt F₁ F₂ ε n s₁ s₂ m k) :
    containerIsLeaf F₁ F₂ ε n s₁ s₂ m T := by
  by_contra hnl
  obtain ⟨_, hs₁_ge, hs₂_ge, _, hq_ge, _, _, hm_lt, _, _, _⟩ := params_bounds hn hlog hsm hm_ub
  obtain ⟨c₁, c₂, c₃, hsum, hc1, hc2, hc3⟩ :=
    (containerTreeAt_invariants hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ k).2 T hT |>.2.2.2 hnl
  simp only [containerIsLeaf_iff, not_or, not_lt] at hnl
  obtain ⟨hs1_T, hs2_T, _, hF_T, _⟩ := hnl
  set q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; set δ := (2 : ℝ)⁻¹ ^ 15 * ε ^ 2
  have hδ_pos : 0 < δ := by positivity
  have h1d_nn : 0 ≤ 1 - δ := by
    have : ε ^ 2 < 1 := by nlinarith
    dsimp only [δ]; linarith
  have hlog_exp_le : ∀ {c : ℕ} {A : Finset G}, 1 ≤ #A →
      (#A : ℝ) ≤ (1 - δ) ^ c * (n : ℝ) → (c : ℝ) ≤ 2 ^ 15 * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
    intro c A hA hAc
    have hsub : 1 - δ ≤ Real.exp (-δ) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)
    have hpow : (1 - δ) ^ c ≤ Real.exp (-((c : ℝ) * δ)) :=
      (pow_le_pow_left₀ h1d_nn hsub c).trans_eq (by rw [← Real.exp_nat_mul, mul_neg])
    have hcancel : Real.exp ((c : ℝ) * δ) * Real.exp (-((c : ℝ) * δ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hle_n : Real.exp ((c : ℝ) * δ) ≤ (n : ℝ) := by
      have hmul : (1 : ℝ) ≤ Real.exp (-((c : ℝ) * δ)) * (n : ℝ) :=
        (by exact_mod_cast hA : (1 : ℝ) ≤ (#A : ℝ)).trans
          (hAc.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg n)))
      calc Real.exp ((c : ℝ) * δ) = Real.exp ((c : ℝ) * δ) * 1 := (mul_one _).symm
        _ ≤ Real.exp ((c : ℝ) * δ) * (Real.exp (-((c : ℝ) * δ)) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (n : ℝ) := by rw [← mul_assoc, hcancel, one_mul]
    have hcδ : (c : ℝ) * δ ≤ Real.log (n : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos ((c : ℝ) * δ)) hle_n
    simpa [δ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (le_div_iff₀ hδ_pos).mpr hcδ
  have hc1_le := hlog_exp_le (hs₁_ge.trans hs1_T) hc1
  have hc2_le := hlog_exp_le ((by omega : 1 ≤ 2).trans (hs₂_ge.trans hs2_T)) hc2
  have hc3_lt : (c₃ : ℝ) < 2 ^ 16 * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
    have hF_le : (#(F₁ * F₂) : ℝ) ≤ (#T.2.2 : ℝ) + (m : ℝ) := by exact_mod_cast hF_T
    have hδq_pos : 0 < δ * (q : ℝ) := mul_pos hδ_pos (by exact_mod_cast hq_ge)
    have hlt :
        (c₃ : ℝ) * (δ * (q : ℝ)) < (2 ^ 16 * ε⁻¹ ^ 2 * Real.log (n : ℝ)) * (δ * (q : ℝ)) := by
      calc (c₃ : ℝ) * (δ * (q : ℝ)) = (c₃ : ℝ) * δ * (q : ℝ) := by ring
        _ ≤ (m : ℝ) := by linarith
        _ < 2 * (q : ℝ) * Real.log (n : ℝ) := hm_lt
        _ = (2 ^ 16 * ε⁻¹ ^ 2 * Real.log (n : ℝ)) * (δ * (q : ℝ)) := by
            dsimp only [δ]; field_simp [hε.ne']
    exact lt_of_mul_lt_mul_right hlt hδq_pos.le
  have hk_lt : (k : ℝ) < 2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
    have : (k : ℝ) = (c₁ : ℝ) + (c₂ : ℝ) + (c₃ : ℝ) := by exact_mod_cast hsum.symm
    linarith
  have hk' : (⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ + 1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show ⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ + 1 ≤ k by omega)
  linarith [Nat.lt_floor_add_one (2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ))]

/-- Comparison connecting `2 ^ 17` threshold to `⌊2 ^ 18 * ε⁻¹ ^ 2 * Real.log n⌋₊`. -/
lemma le_floor_two_pow_eighteen {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn : 3 ≤ n) :
    ⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ + 3 ≤ ⌊2 ^ 18 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ := by
  have hlog1 := log_gt_one_of_three_le hn
  have heps : 1 < ε⁻¹ ^ 2 := by have : 1 < ε⁻¹ := (one_lt_inv₀ hε).mpr hε1; nlinarith
  have h1 : 1 ≤ ε⁻¹ ^ 2 * Real.log (n : ℝ) := by nlinarith
  have hle := Nat.floor_le (by linarith : 0 ≤ 2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ))
  exact Nat.le_floor (by push_cast; linarith)

/-! ### Main container family theorems (`\label{thm:containerfamily}`) -/

/-- Container family theorem (`arXiv:2108.06253`, Theorem 2.2, `\label{thm:containerfamily}`,
`main.tex:212-225`) in an arbitrary group `[Group G]`. -/
theorem thm_containerfamily {G : Type*} [Group G] [DecidableEq G]
    {ε : ℝ} (hε : 0 < ε) {n s₁ s₂ m : ℕ} (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ))
    (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m) (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ))
    {F₁ F₂ : Finset G} (hF₁ : #F₁ = n) (hF₂ : #F₂ = n) :
    let F := F₁ * F₂
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      (#𝒜 : ℝ) ≤ Real.exp (2 ^ 20 * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) *
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2)) ∧
      (∀ ⦃X₁ X₂ : Finset G⦄, X₁ ⊆ F₁ → #X₁ = s₁ → X₂ ⊆ F₂ → #X₂ = s₂ → #(X₁ * X₂) ≤ m →
        ∃ T ∈ 𝒜, X₁ ⊆ T.1 ∧ X₂ ⊆ T.2.1 ∧ T.2.2 ⊆ X₁ * X₂) ∧
      (∀ T ∈ 𝒜, T.1 ⊆ F₁ ∧ T.2.1 ⊆ F₂ ∧ T.2.2 ⊆ F ∧
        (max (#T.1 : ℝ) (#T.2.1 : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∨
          (#((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 * p.2 ∉ T.2.2)) : ℝ) ≤
            ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ))) := by
  classical
  dsimp only
  by_cases hn1 : n ≤ 1
  · have hlog0 : Real.log (n : ℝ) = 0 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    have hm0 : m = 0 := Nat.cast_nonpos.mp (by rw [hlog0, mul_zero] at hm_ub; exact hm_ub)
    have hs10 : s₁ = 0 := by omega
    have hs20 : s₂ = 0 := by omega
    refine ⟨{(∅, ∅, ∅)}, by simp [hlog0], fun X₁ X₂ _ hX₁ _ hX₂ _ ↦ ?_, fun T hT ↦ ?_⟩
    · rw [hs10, card_eq_zero] at hX₁; rw [hs20, card_eq_zero] at hX₂; subst hX₁ hX₂
      exact ⟨(∅, ∅, ∅), mem_singleton_self _, Subset.rfl, Subset.rfl, empty_subset _⟩
    · rw [mem_singleton] at hT; subst hT; simp [hm0, hlog0]
  have hn2_ge : 2 ≤ n := by omega
  have hlog_ge_half : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2_ge))
  by_cases hε1 : 1 ≤ ε
  · refine ⟨{(F₁, F₂, ∅)}, ?_, fun X₁ X₂ hX₁ _ hX₂ _ _ ↦
        ⟨(F₁, F₂, ∅), mem_singleton_self _, hX₁, hX₂, empty_subset _⟩, fun T hT ↦ ?_⟩
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := hlog_ge_half.le.trans' (by norm_num)
      simpa using Real.one_le_exp (by positivity :
        0 ≤ 2 ^ 20 * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2))
    · rw [mem_singleton] at hT; subst hT
      refine ⟨Subset.rfl, Subset.rfl, empty_subset _, Or.inr ?_⟩
      simp only [notMem_empty, not_false_eq_true, filter_true, card_product, Nat.cast_mul]
      have h1 : (1 : ℝ) ≤ ε ^ 2 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (#F₁ : ℝ) * (#F₂ : ℝ) by positivity]
  push Not at hε1
  by_cases hn2 : n = 2
  · have hm_pos : 1 ≤ m := (Nat.succ_le_of_lt (Nat.cast_pos.mp
        ((by norm_num : (0 : ℝ) < 1 / 2).trans hlog_ge_half |>.trans_le hlog))).trans hsm
    let 𝒜 := (F₁.powerset ×ˢ F₂.powerset).image (fun p ↦ (p.1, p.2, p.1 * p.2))
    refine ⟨𝒜, ?_, fun X₁ X₂ hX₁ _ hX₂ _ _ ↦ ⟨(X₁, X₂, X₁ * X₂), mem_image.mpr ⟨(X₁, X₂),
        mem_product.mpr ⟨mem_powerset.mpr hX₁, mem_powerset.mpr hX₂⟩, rfl⟩,
        Subset.rfl, Subset.rfl, Subset.rfl⟩, fun T hT ↦ ?_⟩
    · have hcard : (#𝒜 : ℝ) ≤ 16 := by
        exact_mod_cast (card_image_le (s := F₁.powerset ×ˢ F₂.powerset)).trans_eq
          (by rw [card_product, card_powerset, card_powerset, hF₁, hF₂, hn2]; norm_num)
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
        (Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)).mpr (by exact_mod_cast hm_pos)
      have heps : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
        have : 1 ≤ ε⁻¹ := le_of_lt ((one_lt_inv₀ hε).mpr hε1); nlinarith
      have hlog_pow : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : ((1 / 2 : ℝ) ^ (2 : ℝ)) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        norm_num at h1
        exact h1.trans (Real.rpow_le_rpow (by norm_num) hlog_ge_half.le (by norm_num))
      have hexp_ge : (2 ^ 18 : ℝ) ≤
          2 ^ 20 * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
        have : (1 : ℝ) * 1 * (1 / 4) ≤
            ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
        linarith
      exact hcard.trans (le_trans (by norm_num : (16 : ℝ) ≤ 2 ^ 18 + 1)
        ((by simpa [add_comm] using Real.add_one_le_exp (2 ^ 18 : ℝ) :
          (2 ^ 18 + 1 : ℝ) ≤ Real.exp (2 ^ 18)).trans (Real.exp_le_exp.mpr hexp_ge)))
    · rw [mem_image] at hT; rcases hT with ⟨⟨A₁, A₂⟩, hA, rfl⟩
      rw [mem_product, mem_powerset, mem_powerset] at hA
      refine ⟨hA.1, hA.2, mul_subset_mul hA.1 hA.2, Or.inr ?_⟩
      have hemp : (A₁ ×ˢ A₂).filter (fun p ↦ p.1 * p.2 ∉ A₁ * A₂) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
          rw [mem_filter, mem_product] at hp; exact hp.2 (mul_mem_mul hp.1.1 hp.1.2)
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  have hn : 3 ≤ n := by omega
  obtain ⟨hlog1, _, _, _, hq_ge, _, hq_le_div, _, _, _, _⟩ := params_bounds hn hlog hsm hm_ub
  set q := ⌊(m : ℝ) / Real.log (n : ℝ)⌋₊; set b := ⌈Real.sqrt (q : ℝ)⌉₊
  set d := ⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ + 3
  let leaves := (containerTreeAt F₁ F₂ ε n s₁ s₂ m d).filter
    (fun T ↦ s₁ ≤ #T.1 ∧ s₂ ≤ #T.2.1 ∧ #(F₁ * F₂) ≤ #T.2.2 + m)
  refine ⟨leaves.image (fun T ↦ (T.1, T.2.1, (F₁ * F₂) \ T.2.2)), ?_, ?_, ?_⟩
  · have hinv := (containerTreeAt_invariants hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ d).1
    set M := if b = 1 then n ^ 5 else n ^ (4 * b); let cM : ℝ := if b = 1 then 5 else 4 * (b : ℝ)
    have hcard : (#(leaves.image (fun T ↦ (T.1, T.2.1, (F₁ * F₂) \ T.2.2))) : ℝ) ≤ (M : ℝ) ^ d := by
      exact_mod_cast (card_image_le.trans ((card_filter_le _ _).trans hinv))
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_le : (d : ℝ) ≤ (2 ^ 17 + 3) * ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ 2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ))
      have heps : 1 < ε⁻¹ ^ 2 := by have : 1 < ε⁻¹ := (one_lt_inv₀ hε).mpr hε1; nlinarith
      have h1 : 1 ≤ ε⁻¹ ^ 2 * Real.log (n : ℝ) := by nlinarith
      have hd' : (d : ℝ) = (⌊2 ^ 17 * ε⁻¹ ^ 2 * Real.log (n : ℝ)⌋₊ : ℝ) + 3 := by
        dsimp only [d]; push_cast; rfl
      linarith
    have hrpow_id : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hlog_pos]; norm_num
    have hM_exp : (M : ℝ) ^ d = Real.exp (cM * (d : ℝ) * Real.log (n : ℝ)) := by
      dsimp only [M, cM]
      split_ifs <;>
      · push_cast; conv_lhs => rw [← pow_mul, ← Real.exp_log hn_pos, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
    have hsqrt_div : Real.sqrt (q : ℝ) ≤ Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_div (Nat.cast_nonneg m)]; exact Real.sqrt_le_sqrt hq_le_div
    have hcM_ub : cM ≤ 7 * Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      dsimp only [cM]; split_ifs with hb1
      · have h1q : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg q)]; exact_mod_cast hq_ge
        calc (5 : ℝ) ≤ 7 * Real.sqrt (q : ℝ) := by linarith
          _ ≤ 7 * (Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrt_div (by norm_num)
          _ = 7 * Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by rw [mul_div_assoc]
      · have hq2 : 2 ≤ q := by
          by_contra hqlt; have hq1 : q = 1 := by omega
          exact hb1 (by dsimp only [b]; rw [hq1]; norm_num)
        have hsqrt_q : (4 / 3 : ℝ) < Real.sqrt (q : ℝ) := by
          rw [Real.lt_sqrt (by norm_num)]; have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          linarith
        have hb_ub : (b : ℝ) < (7 / 4 : ℝ) * Real.sqrt (q : ℝ) := by
          linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (q : ℝ))]
        calc 4 * (b : ℝ) ≤ 7 * Real.sqrt (q : ℝ) := by linarith
          _ ≤ 7 * (Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrt_div (by norm_num)
          _ = 7 * Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by rw [mul_div_assoc]
    have hsqrt_log_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hlog_div : Real.log (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) =
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => arg 1; arg 1; rw [← Real.mul_self_sqrt hlog_pos.le]
      rw [mul_div_cancel_right₀ _ hsqrt_log_pos.ne', hrpow_id]
    have hexp_le : cM * (d : ℝ) * Real.log (n : ℝ) ≤
        2 ^ 20 * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc cM * (d : ℝ) * Real.log (n : ℝ)
          ≤ (7 * Real.sqrt (m : ℝ) / Real.sqrt (Real.log (n : ℝ))) *
              ((2 ^ 17 + 3) * ε⁻¹ ^ 2 * Real.log (n : ℝ)) * Real.log (n : ℝ) := by gcongr
        _ = 7 * (2 ^ 17 + 3) * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) *
            (Real.log (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
        _ = 7 * (2 ^ 17 + 3) * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) *
            Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hlog_div]
        _ ≤ 2 ^ 20 * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) * Real.log (n : ℝ) ^ ((3 : ℝ) / 2) := by
            gcongr; norm_num
    exact hcard.trans (hM_exp ▸ Real.exp_le_exp.mpr hexp_le)
  · intro X₁ X₂ hX₁ hsX₁ hX₂ hsX₂ hprod
    obtain ⟨T, hT, hT1, hT2, hT3⟩ :=
      containerTreeAt_covering hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ hX₁ hsX₁ hX₂ hsX₂ hprod d
    have hT_leaf : T ∈ leaves := by
      refine mem_filter.mpr ⟨hT, hsX₁ ▸ card_le_card hT1, hsX₂ ▸ card_le_card hT2, ?_⟩
      have hpart := card_sdiff_add_card_inter (F₁ * F₂) (X₁ * X₂)
      have hinter : #((F₁ * F₂) ∩ (X₁ * X₂)) ≤ m := (card_le_card inter_subset_right).trans hprod
      have hsd : #((F₁ * F₂) \ (X₁ * X₂)) ≤ #T.2.2 := card_le_card hT3
      omega
    refine ⟨(T.1, T.2.1, (F₁ * F₂) \ T.2.2), mem_image_of_mem _ hT_leaf, hT1, hT2, fun x hx ↦ ?_⟩
    rw [mem_sdiff] at hx; by_contra hxnot; exact hx.2 (hT3 (mem_sdiff.mpr ⟨hx.1, hxnot⟩))
  · intro T' hT'; rw [mem_image] at hT'; rcases hT' with ⟨T, hTm, rfl⟩
    rw [mem_filter] at hTm; rcases hTm with ⟨hT, hs1_T, hs2_T, hF_T⟩
    obtain ⟨hsub1, hsub2, _, _⟩ :=
      (containerTreeAt_invariants hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ d).2 T hT
    have hleaf := claim_treedepth hε hε1 hn hlog hs hsm hm_ub hF₁ hF₂ (le_rfl : d ≤ d) hT
    rw [containerIsLeaf_iff] at hleaf; refine ⟨hsub1, hsub2, sdiff_subset, ?_⟩
    rcases hleaf with h | h | h | h | h
    · exact absurd h (not_lt.mpr hs1_T)
    · exact absurd h (not_lt.mpr hs2_T)
    · exact Or.inl h.le
    · exact absurd h (not_lt.mpr hF_T)
    · right
      have heq_edges : #((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 * p.2 ∉ (F₁ * F₂) \ T.2.2)) =
          #(mulTripleHypergraph T.1 T.2.1 T.2.2).edges := by
        rw [card_mulTripleHypergraph_edges]; apply congrArg card; ext p
        simp only [mem_filter, mem_product, mem_sdiff]
        exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨⟨h1, h2⟩, by
          by_contra hp; exact hn ⟨mul_mem_mul (hsub1 h1) (hsub2 h2), hp⟩⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, h2⟩, fun hm ↦ hm.2 hp⟩⟩
      rw [heq_edges]; exact h.le

/-- Additive-group container family theorem (`arXiv:2108.06253`, Theorem 2.2,
`\label{thm:containerfamily}`) transferred from `thm_containerfamily` via `Multiplicative.ofAdd`. -/
theorem thm_containerfamily_add {G : Type*} [AddGroup G] [DecidableEq G]
    {ε : ℝ} (hε : 0 < ε) {n s₁ s₂ m : ℕ} (hlog : Real.log (n : ℝ) ≤ (s₂ : ℝ))
    (hs : s₁ ≤ s₂) (hsm : s₂ ≤ m) (hm_ub : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ))
    {F₁ F₂ : Finset G} (hF₁ : #F₁ = n) (hF₂ : #F₂ = n) :
    let F := F₁ + F₂
    ∃ 𝒜 : Finset (Finset G × Finset G × Finset G),
      (#𝒜 : ℝ) ≤ Real.exp (2 ^ 20 * ε⁻¹ ^ 2 * Real.sqrt (m : ℝ) *
        Real.log (n : ℝ) ^ ((3 : ℝ) / 2)) ∧
      (∀ ⦃X₁ X₂ : Finset G⦄, X₁ ⊆ F₁ → #X₁ = s₁ → X₂ ⊆ F₂ → #X₂ = s₂ → #(X₁ + X₂) ≤ m →
        ∃ T ∈ 𝒜, X₁ ⊆ T.1 ∧ X₂ ⊆ T.2.1 ∧ T.2.2 ⊆ X₁ + X₂) ∧
      (∀ T ∈ 𝒜, T.1 ⊆ F₁ ∧ T.2.1 ⊆ F₂ ∧ T.2.2 ⊆ F ∧
        (max (#T.1 : ℝ) (#T.2.1 : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∨
          (#((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 + p.2 ∉ T.2.2)) : ℝ) ≤
            ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ))) := by
  classical
  dsimp only
  obtain ⟨𝒜', hcard', hcov', hstr'⟩ := thm_containerfamily hε hlog hs hsm hm_ub
    (card_image_of_injective F₁ Multiplicative.ofAdd.injective |>.trans hF₁)
    (card_image_of_injective F₂ Multiplicative.ofAdd.injective |>.trans hF₂)
  let toAddImg : Finset (Multiplicative G) → Finset G := fun S ↦ S.image Multiplicative.toAdd
  let 𝒜 := 𝒜'.image (fun T ↦ (toAddImg T.1, toAddImg T.2.1, toAddImg T.2.2))
  have himg_add_mul : ∀ A B : Finset G,
      (A + B).image Multiplicative.ofAdd =
        A.image Multiplicative.ofAdd * B.image Multiplicative.ofAdd := fun A B ↦ by
    ext z; simp only [mem_image, mem_add, mem_mul]
    exact ⟨by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩⟩
  have htoAdd_ofAdd : ∀ A : Finset G, toAddImg (A.image Multiplicative.ofAdd) = A := fun A ↦ by
    ext x; simp [toAddImg]
  refine ⟨𝒜, (by exact_mod_cast card_image_le : (#𝒜 : ℝ) ≤ (#𝒜' : ℝ)).trans hcard', ?_, ?_⟩
  · intro X₁ X₂ hX₁ hsX₁ hX₂ hsX₂ hprod
    have hprod' : #(X₁.image Multiplicative.ofAdd * X₂.image Multiplicative.ofAdd) ≤ m := by
      rw [← himg_add_mul, card_image_of_injective _ Multiplicative.ofAdd.injective]; exact hprod
    obtain ⟨T, hTm, hT1, hT2, hT3⟩ := hcov' (image_subset_image hX₁)
      ((card_image_of_injective X₁ Multiplicative.ofAdd.injective).trans hsX₁)
      (image_subset_image hX₂)
      ((card_image_of_injective X₂ Multiplicative.ofAdd.injective).trans hsX₂) hprod'
    refine ⟨(toAddImg T.1, toAddImg T.2.1, toAddImg T.2.2), mem_image_of_mem _ hTm,
      htoAdd_ofAdd X₁ ▸ image_subset_image hT1, htoAdd_ofAdd X₂ ▸ image_subset_image hT2, ?_⟩
    rw [← htoAdd_ofAdd (X₁ + X₂), himg_add_mul]; exact image_subset_image hT3
  · intro T' hT'; rw [mem_image] at hT'; rcases hT' with ⟨T, hTm, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hstr' T hTm
    have hc1 : #(toAddImg T.1) = #T.1 := card_image_of_injective _ Multiplicative.toAdd.injective
    have hc2 : #(toAddImg T.2.1) = #T.2.1 :=
      card_image_of_injective _ Multiplicative.toAdd.injective
    refine ⟨htoAdd_ofAdd F₁ ▸ image_subset_image h1, htoAdd_ofAdd F₂ ▸ image_subset_image h2,
      by rw [← htoAdd_ofAdd (F₁ + F₂), himg_add_mul]; exact image_subset_image h3, ?_⟩
    rcases h4 with h4 | h4
    · left; simpa [hc1, hc2] using h4
    · right
      have hfilt :
          #((toAddImg T.1 ×ˢ toAddImg T.2.1).filter (fun p ↦ p.1 + p.2 ∉ toAddImg T.2.2)) =
            #((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 * p.2 ∉ T.2.2)) := by
        refine card_bij (fun p _ ↦ (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2))
          (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun p hp ↦ ?_)
        · rw [mem_filter, mem_product] at hp ⊢
          exact ⟨⟨by simpa [toAddImg] using hp.1.1, by simpa [toAddImg] using hp.1.2⟩,
            fun hm ↦ hp.2 (mem_image.mpr ⟨_, hm, rfl⟩)⟩
        · exact Prod.ext (Multiplicative.ofAdd.injective (congrArg Prod.fst hEq))
            (Multiplicative.ofAdd.injective (congrArg Prod.snd hEq))
        · rw [mem_filter, mem_product] at hp
          refine ⟨(Multiplicative.toAdd p.1, Multiplicative.toAdd p.2), ?_, by ext <;> rfl⟩
          rw [mem_filter, mem_product]
          refine ⟨⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, fun hmem ↦ ?_⟩
          rcases mem_image.mp hmem with ⟨z, hz, hzEq⟩
          have hz' : z = p.1 * p.2 := Multiplicative.toAdd.injective (by simpa using hzEq)
          exact hp.2 (hz' ▸ hz)
      rw [hfilt, hc1, hc2]; exact h4

end Papers.arxiv_2108_06253
