module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiruk Lahiri, Ilan Newman, Nithin Varma,
   "Parameterized Convexity Testing", arXiv:2110.13012, https://arxiv.org/abs/2110.13012.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13012.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao's Principle, Deterministic Query Traces, and Faber–Schauder Sawtooth Family

This module supplies the Yao minimax derandomization lemma, deterministic query-trace lemmas, and
the integer-lattice Faber–Schauder sawtooth family (convexity of `P_0`, uniform Lipschitz slope
bound, and interpolated `(1/4)`-farness of `P_1` for every fractional phase `α ∈ [0, 1]`) used in
Section 5 (Lower Bound) of Abhiruk Lahiri, Ilan Newman, and Nithin Varma, *Parameterized Convexity
Testing* (`arXiv:2110.13012`).

## Main definitions

* `runQueriesAux`, `runQueries`: exact query trace of a deterministic oracle algorithm `DetAlgo n`.
* `mapDetAlgo`: oracle-response post-composition preserving query bounds.
* `sawtooth`: dyadic sawtooth basis function `S_t(x) = min (x % 2^(t+1)) (2^(t+1) - x % 2^(t+1))`.
* `fsK`, `fsB`, `fsA`, `fsR`, `fsMaxSlope`, `fsU`, `fsFunc`, `fsFuncInterp`: Faber–Schauder
  parameter tower, function family on `Fin (2^L + 1)`, and linear interpolants on `Fin (2^L)`.
* `fsBox0`, `fsBox1`: uniform integer-box supports of the convex (`P_0`) and far-from-convex
  (`P_1`) hard distributions.

## Main results

* `yao_derandomize`: Yao's minimax principle for `RandAlgo n` over arbitrary finite distributions
  of real-valued functions `Fin n → ℝ`.
* `runQueries_length_le`, `runQueries_eq_and_detEval_eq_of_eq_on_runQueries`: deterministic query
  trace length and agreement invariance.
* `fsFunc_slope_bound`: uniform Lipschitz bound `|Δ(fsFunc L v)| ≤ fsMaxSlope L`.
* `fsFunc_isConvex_of_mem_fsBox0`: every function in `fsBox0 L` (`L ≥ 5`) is convex.
* `fsFunc_interp_far_of_mem_fsBox1`: for every `α ∈ [0, 1]` and `v ∈ fsBox1 L tStar` (`4 ≤ tStar`),
  the linearly interpolated function `fsFuncInterp L v α` on `Fin (2^L)` has Hamming distance at
  least `2^L / 4` from every convex function on `Fin (2^L)`.
* `fsFunc_far_of_mem_fsBox1`: every function in `fsBox1 L tStar` (`4 ≤ tStar`) has Hamming
  distance at least `2^L / 4` from every convex function on `Fin (2^L + 1)`.
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Yao's Principle and Deterministic Query Traces -/

/-- Yao's principle for `RandAlgo n = ProbOracleComp (funcSpec n) Bool`: for any `q`-query
randomized adaptive algorithm `T` and any finitely supported real weight function `w` on
`Fin n → ℝ`, there exists a `q`-query deterministic adaptive algorithm `A : DetAlgo n` achieving
at least the same weighted acceptance sum. -/
theorem yao_derandomize {n q : ℕ} (T : RandAlgo n)
    (hT : Cslib.ProbOracleComp.IsQueryBounded T q)
    (W : Finset (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) :
    ∃ A : DetAlgo n, A.IsQueryBounded q ∧
      ∑ f ∈ W, w f * acceptProb T f ≤
        ∑ f ∈ W, w f * (if detEval A f then 1 else 0) := by
  classical
  induction T using Cslib.OracleComp.induction generalizing q W with
  | pure b =>
    refine ⟨pure b, .pure b q, ?_⟩
    refine le_of_eq (sum_congr rfl fun f _ => ?_)
    rw [acceptProb_pure, detEval_pure]
  | query_bind op cont ih =>
    cases op with
    | inl m =>
      have hcost := (Cslib.OracleComp.IsCostBounded.liftBind_iff).mp hT
      have hsub : ∀ i : Fin (m + 1), Cslib.ProbOracleComp.IsQueryBounded (cont i) q := by
        intro i
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, Sum.elim_inl, Nat.sub_zero] using
          hcost.2 i
      have havg : ∀ f : Fin n → ℝ,
          acceptProb (PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inl m)) cont) f =
            ∑ i : Fin (m + 1), (Cslib.ProbComp.unifOracle m i).toReal * acceptProb (cont i) f := by
        intro f
        have hstep : PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inl m)) cont =
            Cslib.OracleComp.query (spec := Cslib.probOracleSpec (funcSpec n)) (Sum.inl m) >>=
              cont := by
          rw [PFunctor.FreeM.bind_eq_bind]
        rw [hstep, acceptProb_eq, Cslib.Code.decodeLaw_bind, Cslib.Code.decodeLaw_query_inl,
          PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        refine sum_congr rfl fun i _ => ?_
        rw [ENNReal.toReal_mul, acceptProb_eq]
      have hsum_eq : ∑ f ∈ W,
            w f * acceptProb (PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inl m)) cont) f =
          ∑ i : Fin (m + 1), (Cslib.ProbComp.unifOracle m i).toReal *
            (∑ f ∈ W, w f * acceptProb (cont i) f) := by
        simp_rw [havg, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        refine sum_congr rfl fun f _ => by ring
      have hprob_sum : ∑ i : Fin (m + 1), (Cslib.ProbComp.unifOracle m i).toReal = 1 := by
        have h1 := (Cslib.ProbComp.unifOracle m).tsum_coe
        rw [tsum_fintype] at h1
        rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
      have hex_i : ∃ i : Fin (m + 1),
          ∑ f ∈ W,
              w f * acceptProb (PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inl m)) cont) f ≤
            ∑ f ∈ W, w f * acceptProb (cont i) f := by
        by_contra hall
        push Not at hall
        let S := ∑ f ∈ W,
          w f * acceptProb (PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inl m)) cont) f
        have hlt : ∑ i : Fin (m + 1), (Cslib.ProbComp.unifOracle m i).toReal *
            (∑ f ∈ W, w f * acceptProb (cont i) f) <
            ∑ i : Fin (m + 1), (Cslib.ProbComp.unifOracle m i).toReal * S := by
          refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hall i))
            ENNReal.toReal_nonneg) ?_
          have hpos_ex : ∃ i : Fin (m + 1), 0 < (Cslib.ProbComp.unifOracle m i).toReal := by
            by_contra hzero
            push Not at hzero
            have h0 : ∑ i : Fin (m + 1), (Cslib.ProbComp.unifOracle m i).toReal ≤ 0 :=
              sum_nonpos fun i _ => hzero i
            linarith
          obtain ⟨i0, hi0⟩ := hpos_ex
          exact ⟨i0, mem_univ i0, mul_lt_mul_of_pos_left (hall i0) hi0⟩
        rw [← sum_mul, hprob_sum, one_mul] at hlt
        linarith
      obtain ⟨i0, hi0⟩ := hex_i
      obtain ⟨A, hAq, hAle⟩ := ih i0 (hsub i0) W
      exact ⟨A, hAq, le_trans hi0 hAle⟩
    | inr x =>
      have hcost := (Cslib.OracleComp.IsCostBounded.liftBind_iff).mp hT
      have hq1 : 1 ≤ q := hcost.1
      have hsub : ∀ y : ℝ, Cslib.ProbOracleComp.IsQueryBounded (cont y) (q - 1) := by
        intro y
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, Sum.elim_inr] using hcost.2 y
      have hstep_prob : ∀ f : Fin n → ℝ,
          acceptProb (PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inr x)) cont) f =
            acceptProb (cont (f x)) f := by
        intro f
        have hstep : PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inr x)) cont =
            Cslib.OracleComp.query (spec := Cslib.probOracleSpec (funcSpec n)) (Sum.inr x) >>=
              cont := by
          rw [PFunctor.FreeM.bind_eq_bind]
        rw [hstep, acceptProb_eq, Cslib.Code.decodeLaw_bind, Cslib.Code.decodeLaw_query_inr,
          PMF.pure_bind, acceptProb_eq]
      have hfiber : ∀ y : ℝ, ∃ Ay : DetAlgo n, Ay.IsQueryBounded (q - 1) ∧
          ∑ f ∈ W.filter (fun f => f x = y), w f * acceptProb (cont y) f ≤
            ∑ f ∈ W.filter (fun f => f x = y), w f * (if detEval Ay f then 1 else 0) :=
        fun y => ih y (hsub y) (W.filter (fun f => f x = y))
      let contDet : ℝ → DetAlgo n := fun y => (hfiber y).choose
      let A : DetAlgo n := Cslib.OracleComp.query (spec := funcSpec n) x >>= contDet
      have hAq : A.IsQueryBounded q := by
        have hb := (Cslib.OracleComp.IsCostBounded.query x).bind (fun y => (hfiber y).choose_spec.1)
        exact hb.mono (by omega)
      refine ⟨A, hAq, ?_⟩
      have hpartL : ∑ f ∈ W,
            w f * acceptProb (PFunctor.FreeM.bind (Cslib.OracleComp.query (Sum.inr x)) cont) f =
          ∑ y ∈ W.image (fun f => f x),
            ∑ f ∈ W.filter (fun f => f x = y), w f * acceptProb (cont y) f := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := W.image (fun f => f x))
          (g := fun f => f x) (fun f hf => mem_image_of_mem _ hf)]
        refine sum_congr rfl fun y _ => sum_congr rfl fun f hf => ?_
        rw [hstep_prob f, (mem_filter.mp hf).2]
      have hpartR : ∑ f ∈ W, w f * (if detEval A f then 1 else 0) =
          ∑ y ∈ W.image (fun f => f x),
            ∑ f ∈ W.filter (fun f => f x = y), w f * (if detEval (contDet y) f then 1 else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := W.image (fun f => f x))
          (g := fun f => f x) (fun f hf => mem_image_of_mem _ hf)]
        refine sum_congr rfl fun y _ => sum_congr rfl fun f hf => ?_
        rw [detEval_query_bind, (mem_filter.mp hf).2]
      rw [hpartL, hpartR]
      exact sum_le_sum fun y _ => (hfiber y).choose_spec.2

/-- Execute `A : DetAlgo n` against `f : Fin n → ℝ`, accumulating queried indices into `acc`. -/
def runQueriesAux {n : ℕ} (A : DetAlgo n) (f : Fin n → ℝ) (acc : List (Fin n)) :
    Bool × List (Fin n) :=
  (Cslib.OracleComp.interpret (m := StateM (List (Fin n)))
    (fun q s => (f q, q :: s)) A).run acc

/-- Exact list of indices queried by `A : DetAlgo n` on `f : Fin n → ℝ`. -/
def runQueries {n : ℕ} (A : DetAlgo n) (f : Fin n → ℝ) : List (Fin n) :=
  (runQueriesAux A f []).2

/-- `runQueriesAux` on a pure result returns the result and leaves the accumulator unchanged. -/
theorem runQueriesAux_pure {n : ℕ} (b : Bool) (f : Fin n → ℝ) (acc : List (Fin n)) :
    runQueriesAux (pure b) f acc = (b, acc) := by
  unfold runQueriesAux
  rw [Cslib.OracleComp.interpret_pure]
  rfl

/-- `runQueriesAux` on a query prepends the queried index to the accumulator. -/
theorem runQueriesAux_query_bind {n : ℕ} (q : Fin n) (cont : ℝ → DetAlgo n)
    (f : Fin n → ℝ) (acc : List (Fin n)) :
    runQueriesAux (Cslib.OracleComp.query (spec := funcSpec n) q >>= cont) f acc =
      runQueriesAux (cont (f q)) f (q :: acc) := by
  unfold runQueriesAux
  rw [Cslib.OracleComp.interpret_bind, Cslib.OracleComp.interpret_query]
  rfl

/-- The boolean result returned by `runQueriesAux` agrees with `detEval`. -/
theorem runQueriesAux_fst {n : ℕ} (A : DetAlgo n) (f : Fin n → ℝ) (acc : List (Fin n)) :
    (runQueriesAux A f acc).1 = detEval A f := by
  induction A using Cslib.OracleComp.induction generalizing acc with
  | pure b => rw [runQueriesAux_pure, detEval_pure]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, runQueriesAux_query_bind, detEval_query_bind, ih]

/-- The accumulated query list splits as `runQueries A f ++ acc`. -/
theorem runQueriesAux_snd_append {n : ℕ} (A : DetAlgo n) (f : Fin n → ℝ) (acc : List (Fin n)) :
    (runQueriesAux A f acc).2 = runQueries A f ++ acc := by
  induction A using Cslib.OracleComp.induction generalizing acc with
  | pure b =>
    unfold runQueries
    rw [runQueriesAux_pure, runQueriesAux_pure, List.nil_append]
  | query_bind q cont ih =>
    unfold runQueries
    rw [PFunctor.FreeM.bind_eq_bind, runQueriesAux_query_bind, runQueriesAux_query_bind,
      ih (f q) (q :: acc), ih (f q) [q], List.append_assoc, List.singleton_append]

/-- Query trace of a query-bind node appends the queried index at the end of the continuation's
trace. -/
theorem runQueries_query_bind {n : ℕ} (q : Fin n) (cont : ℝ → DetAlgo n) (f : Fin n → ℝ) :
    runQueries (Cslib.OracleComp.query (spec := funcSpec n) q >>= cont) f =
      runQueries (cont (f q)) f ++ [q] := by
  unfold runQueries
  rw [runQueriesAux_query_bind, runQueriesAux_snd_append]
  rfl

/-- If `A` is `q`-query bounded, then `(runQueries A f).length ≤ q`. -/
theorem runQueries_length_le {n q : ℕ} {A : DetAlgo n} (hA : A.IsQueryBounded q)
    (f : Fin n → ℝ) : (runQueries A f).length ≤ q := by
  induction A using Cslib.OracleComp.induction generalizing q with
  | pure b =>
    unfold runQueries
    rw [runQueriesAux_pure]
    exact Nat.zero_le q
  | query_bind x cont ih =>
    have hcost := (Cslib.OracleComp.IsCostBounded.liftBind_iff).mp hA
    have h1 : 1 ≤ q := hcost.1
    have hsub : (cont (f x)).IsQueryBounded (q - 1) := by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using hcost.2 (f x)
    have hih := ih (f x) hsub
    unfold runQueries
    rw [PFunctor.FreeM.bind_eq_bind, runQueriesAux_query_bind, runQueriesAux_snd_append,
      List.length_append, List.length_singleton]
    omega

/-- If `g` agrees with `f` on every index in `runQueries A f`, then `A` follows the exact same
query trace and returns the same output on `g` as on `f`. -/
theorem runQueries_eq_and_detEval_eq_of_eq_on_runQueries {n : ℕ} (A : DetAlgo n)
    {f g : Fin n → ℝ} (heq : ∀ x ∈ runQueries A f, g x = f x) :
    runQueries A g = runQueries A f ∧ detEval A g = detEval A f := by
  induction A using Cslib.OracleComp.induction with
  | pure b =>
    unfold runQueries
    rw [runQueriesAux_pure, runQueriesAux_pure, detEval_pure, detEval_pure]
    exact ⟨rfl, rfl⟩
  | query_bind q cont ih =>
    have hq_mem : q ∈ runQueries (PFunctor.FreeM.bind (Cslib.OracleComp.query q) cont) f := by
      unfold runQueries
      rw [PFunctor.FreeM.bind_eq_bind, runQueriesAux_query_bind, runQueriesAux_snd_append]
      exact List.mem_append_right _ (List.mem_singleton_self q)
    have hgq : g q = f q := heq q hq_mem
    have hrest : ∀ x ∈ runQueries (cont (f q)) f, g x = f x := by
      intro x hx
      apply heq x
      unfold runQueries
      rw [PFunctor.FreeM.bind_eq_bind, runQueriesAux_query_bind, runQueriesAux_snd_append]
      exact List.mem_append_left _ hx
    obtain ⟨h1, h2⟩ := ih (f q) hrest
    constructor
    · unfold runQueries
      rw [PFunctor.FreeM.bind_eq_bind, runQueriesAux_query_bind, runQueriesAux_query_bind, hgq,
        runQueriesAux_snd_append, runQueriesAux_snd_append, h1]
    · rw [PFunctor.FreeM.bind_eq_bind, detEval_query_bind, detEval_query_bind, hgq, h2]

/-- Post-compose the oracle responses of `A : DetAlgo n` by `φ : Fin n → ℝ → ℝ`. -/
def mapDetAlgo {n : ℕ} (φ : Fin n → ℝ → ℝ) (A : DetAlgo n) : DetAlgo n :=
  Cslib.OracleComp.interpret
    (fun q => (Cslib.OracleComp.query (spec := funcSpec n) q) >>= fun y => pure (φ q y)) A

/-- `mapDetAlgo φ A` preserves query bounds. -/
theorem isQueryBounded_mapDetAlgo {n q : ℕ} (φ : Fin n → ℝ → ℝ) {A : DetAlgo n}
    (hA : A.IsQueryBounded q) : (mapDetAlgo φ A).IsQueryBounded q := by
  induction A using Cslib.OracleComp.induction generalizing q with
  | pure b =>
    unfold mapDetAlgo
    rw [Cslib.OracleComp.interpret_pure]
    exact .pure b q
  | query_bind x cont ih =>
    have hcost := (Cslib.OracleComp.IsCostBounded.liftBind_iff).mp hA
    have hq1 : 1 ≤ q := hcost.1
    have hsub : ∀ y : ℝ, (cont y).IsQueryBounded (q - 1) := fun y => by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using hcost.2 y
    have hstep : mapDetAlgo φ (PFunctor.FreeM.bind (Cslib.OracleComp.query x) cont) =
        (Cslib.OracleComp.query (spec := funcSpec n) x) >>=
          fun y => mapDetAlgo φ (cont (φ x y)) := by
      unfold mapDetAlgo
      rw [PFunctor.FreeM.bind_eq_bind, Cslib.OracleComp.interpret_bind,
        Cslib.OracleComp.interpret_query, bind_assoc]
      simp only [pure_bind]
    rw [hstep]
    have hb : (Cslib.OracleComp.query (spec := funcSpec n) x >>=
        fun y => mapDetAlgo φ (cont (φ x y))).IsQueryBounded (1 + (q - 1)) :=
      (Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) x).bind
        (fun y => ih (φ x y) (hsub (φ x y)))
    exact hb.mono (by omega)

/-- Evaluating `mapDetAlgo φ A` on `f` equals evaluating `A` on `fun x => φ x (f x)`. -/
theorem detEval_mapDetAlgo {n : ℕ} (φ : Fin n → ℝ → ℝ) (A : DetAlgo n) (f : Fin n → ℝ) :
    detEval (mapDetAlgo φ A) f = detEval A (fun x => φ x (f x)) := by
  induction A using Cslib.OracleComp.induction with
  | pure b =>
    unfold mapDetAlgo
    rw [Cslib.OracleComp.interpret_pure, detEval_pure, detEval_pure]
  | query_bind x cont ih =>
    have hstep : mapDetAlgo φ (PFunctor.FreeM.bind (Cslib.OracleComp.query x) cont) =
        (Cslib.OracleComp.query (spec := funcSpec n) x) >>=
          fun y => mapDetAlgo φ (cont (φ x y)) := by
      unfold mapDetAlgo
      rw [PFunctor.FreeM.bind_eq_bind, Cslib.OracleComp.interpret_bind,
        Cslib.OracleComp.interpret_query, bind_assoc]
      simp only [pure_bind]
    rw [hstep, PFunctor.FreeM.bind_eq_bind, detEval_query_bind, detEval_query_bind, ih]

/-! ### Dyadic Sawtooth Basis and Exact Second Differences -/

/-- Dyadic sawtooth wave of level `t` (period `2^(t+1)`, amplitude `2^t`):
`sawtooth t x = min (x % 2^(t+1)) (2^(t+1) - x % 2^(t+1))`. -/
def sawtooth (t x : ℕ) : ℕ :=
  min (x % 2 ^ (t + 1)) (2 ^ (t + 1) - x % 2 ^ (t + 1))

/-- Every sawtooth wave of level `t` is bounded above by `2^t`. -/
theorem sawtooth_le (t x : ℕ) : sawtooth t x ≤ 2 ^ t := by
  unfold sawtooth
  have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  omega

/-- Every sawtooth wave vanishes at `0`. -/
theorem sawtooth_zero (t : ℕ) : sawtooth t 0 = 0 := by
  simp [sawtooth]

/-- Every sawtooth wave of level `t < L` vanishes at `2^L`. -/
theorem sawtooth_pow_two_eq_zero {t L : ℕ} (ht : t < L) : sawtooth t (2 ^ L) = 0 := by
  unfold sawtooth
  have hdvd : 2 ^ (t + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- Exact discrete derivative of `sawtooth t` (`+1` on the rising half, `-1` on the falling half).
-/
theorem sawtooth_step (t x : ℕ) :
    (sawtooth t (x + 1) : ℤ) - (sawtooth t x : ℤ) =
      if x % 2 ^ (t + 1) < 2 ^ t then 1 else -1 := by
  unfold sawtooth
  set m := 2 ^ t
  have hm : 1 ≤ m := Nat.one_le_pow t 2 (by decide)
  have h2m : 2 ^ (t + 1) = 2 * m := by dsimp only [m]; ring
  rw [h2m]
  set r := x % (2 * m)
  have hr : r < 2 * m := Nat.mod_lt x (by omega)
  have hmod1 : (x + 1) % (2 * m) = if r + 1 < 2 * m then r + 1 else 0 := by
    have h1 : (x + 1) % (2 * m) = (r + 1) % (2 * m) := by
      simp only [r, Nat.add_mod, Nat.mod_mod]
    rw [h1]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : r + 1 = 2 * m := by omega
      rw [heq, Nat.mod_self]
  rw [hmod1]
  by_cases hrm : r < m
  · have hlt2m : r + 1 < 2 * m := by omega
    simp only [hrm, hlt2m, ↓reduceIte]
    have hmin1 : min r (2 * m - r) = r := Nat.min_eq_left (by omega)
    have hmin2 : min (r + 1) (2 * m - (r + 1)) = r + 1 := Nat.min_eq_left (by omega)
    rw [hmin1, hmin2]; push_cast; ring
  · simp only [hrm, ↓reduceIte]
    by_cases hlt2m : r + 1 < 2 * m
    · simp only [hlt2m, ↓reduceIte]
      have hmin1 : min r (2 * m - r) = 2 * m - r := Nat.min_eq_right (by omega)
      have hmin2 : min (r + 1) (2 * m - (r + 1)) = 2 * m - (r + 1) := Nat.min_eq_right (by omega)
      rw [hmin1, hmin2]; omega
    · simp only [hlt2m, ↓reduceIte]
      have hr_eq : r = 2 * m - 1 := by omega
      have hmin1 : min r (2 * m - r) = 1 := by rw [hr_eq]; omega
      rw [hmin1]; simp

/-- Exact discrete second difference of `sawtooth t` at `x ≥ 1`. -/
theorem sawtooth_second_diff {t x : ℕ} (hx : 1 ≤ x) :
    ((sawtooth t (x + 1) : ℤ) - (sawtooth t x : ℤ)) -
      ((sawtooth t x : ℤ) - (sawtooth t (x - 1) : ℤ)) =
      if 2 ^ (t + 1) ∣ x then 2 else if 2 ^ t ∣ x then -2 else 0 := by
  have hx1 : (x - 1) + 1 = x := by omega
  have h1 := sawtooth_step t x
  have h0 := sawtooth_step t (x - 1)
  rw [hx1] at h0
  rw [h1, h0]
  set m := 2 ^ t
  have hm : 1 ≤ m := Nat.one_le_pow t 2 (by decide)
  have h2m : 2 ^ (t + 1) = 2 * m := by dsimp only [m]; ring
  rw [h2m]
  set r := x % (2 * m)
  have hr : r < 2 * m := Nat.mod_lt x (by omega)
  have hmod_prev : (x - 1) % (2 * m) = if r = 0 then 2 * m - 1 else r - 1 := by
    have hadd : ((x - 1) % (2 * m) + 1) % (2 * m) = r := by
      dsimp only [r]
      conv_rhs => rw [← hx1]
      simp only [Nat.add_mod, Nat.mod_mod]
    have hp_lt : (x - 1) % (2 * m) < 2 * m := Nat.mod_lt (x - 1) (by omega)
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at hadd ⊢
      by_contra hne
      have hlt : (x - 1) % (2 * m) + 1 < 2 * m := by omega
      rw [Nat.mod_eq_of_lt hlt] at hadd; omega
    · simp only [hr0, ↓reduceIte]
      by_cases hmax : (x - 1) % (2 * m) + 1 = 2 * m
      · rw [hmax, Nat.mod_self] at hadd; omega
      · have hlt : (x - 1) % (2 * m) + 1 < 2 * m := by omega
        rw [Nat.mod_eq_of_lt hlt] at hadd; omega
  have hdvd2m : 2 * m ∣ x ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  have hdvdm : m ∣ x ↔ r = 0 ∨ r = m := by
    constructor
    · intro hd
      have hrm : r % m = 0 := by
        have h1 : x = (2 * m) * (x / (2 * m)) + r := (Nat.div_add_mod x (2 * m)).symm
        have h2 : m ∣ (2 * m) * (x / (2 * m)) := dvd_mul_of_dvd_left (dvd_mul_left m 2) _
        have h3 : m ∣ r := (Nat.dvd_add_right h2).mp (h1 ▸ hd)
        exact Nat.mod_eq_zero_of_dvd h3
      have hq : r = m * (r / m) := by
        conv_lhs => rw [← Nat.div_add_mod r m, hrm, add_zero]
      have hdiv_lt : r / m < 2 := by
        have : m * (r / m) < m * 2 := by linarith
        exact Nat.lt_of_mul_lt_mul_left this
      cases hdv : r / m with
      | zero => left; rw [hq, hdv, mul_zero]
      | succ k =>
        have hk0 : k = 0 := by omega
        right; rw [hq, hdv, hk0]; ring
    · intro h
      have h1 : x = (2 * m) * (x / (2 * m)) + r := (Nat.div_add_mod x (2 * m)).symm
      rw [h1]
      apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_left m 2) _)
      rcases h with hr0 | hrm
      · rw [hr0]; exact dvd_zero m
      · rw [hrm]
  simp only [hmod_prev, hdvd2m, hdvdm]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
    have hlt1 : 0 < m := by omega
    have hlt2 : ¬ (2 * m - 1 < m) := by omega
    simp only [hlt1, hlt2, ↓reduceIte]; ring
  · by_cases hrm : r = m
    · have hm0 : m ≠ 0 := by omega
      simp only [hrm, hm0, or_true, ↓reduceIte]
      have hlt1 : ¬ (m < m) := by omega
      have hlt2 : m - 1 < m := by omega
      simp only [hlt1, hlt2, ↓reduceIte]; ring
    · simp only [hr0, hrm, or_self, ↓reduceIte]
      by_cases hlt : r < m
      · have hlt' : r - 1 < m := by omega
        simp only [hlt, hlt', ↓reduceIte]; ring
      · have hlt' : ¬ (r - 1 < m) := by omega
        simp only [hlt, hlt', ↓reduceIte]; ring

/-- Every higher-level sawtooth (`tStar < t`) is affine on each block
`[j * 2^(tStar + 1), (j + 1) * 2^(tStar + 1)]`. -/
theorem sawtooth_affine_on_block {t tStar j r : ℕ} (ht : tStar < t)
    (hr : r ≤ 2 ^ (tStar + 1)) :
    (sawtooth t (j * 2 ^ (tStar + 1) + r) : ℤ) =
      (sawtooth t (j * 2 ^ (tStar + 1)) : ℤ) +
        (if (j * 2 ^ (tStar + 1)) % 2 ^ (t + 1) < 2 ^ t then (1 : ℤ) else -1) * (r : ℤ) := by
  set w := 2 ^ (tStar + 1)
  set m := 2 ^ t
  have hw_dvd_m : w ∣ m := Nat.pow_dvd_pow 2 ht
  have hw_dvd_2m : w ∣ 2 ^ (t + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h2m : 2 ^ (t + 1) = 2 * m := by dsimp only [m]; ring
  have hw_dvd_rem : w ∣ (j * w) % (2 * m) := by
    have h1 : j * w = (2 * m) * ((j * w) / (2 * m)) + (j * w) % (2 * m) :=
      (Nat.div_add_mod (j * w) (2 * m)).symm
    have h2 : w ∣ j * w := dvd_mul_left w j
    have h3 : w ∣ (2 * m) * ((j * w) / (2 * m)) :=
      dvd_mul_of_dvd_left (h2m ▸ hw_dvd_2m) _
    exact (Nat.dvd_add_right h3).mp (h1 ▸ h2)
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := sawtooth_step t (j * w + r)
    have hih := ih (by omega)
    have hmod_same : ((j * w + r) % (2 * m) < m) ↔ ((j * w) % (2 * m) < m) := by
      obtain ⟨c, hc⟩ := hw_dvd_rem
      obtain ⟨d, hd⟩ := hw_dvd_m
      have hrem_lt : (j * w) % (2 * m) < 2 * m := Nat.mod_lt _ (by positivity)
      have hadd_mod : (j * w + r) % (2 * m) = (j * w) % (2 * m) + r := by
        have hsum_lt : (j * w) % (2 * m) + r < 2 * m := by
          have hw_pos : 0 < w := by positivity
          have hc_lt : c < 2 * d := by nlinarith
          have : c + 1 ≤ 2 * d := hc_lt
          nlinarith
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r < 2 * m)]
        exact Nat.mod_eq_of_lt hsum_lt
      rw [hadd_mod]
      have hw_pos : 0 < w := by positivity
      constructor
      · intro h; omega
      · intro h
        have hc_lt : c < d := by nlinarith
        have : c + 1 ≤ d := hc_lt
        nlinarith
    have hadd_assoc : j * w + (r + 1) = (j * w + r) + 1 := by omega
    rw [hadd_assoc]
    rw [h2m] at hstep hih ⊢
    change ((sawtooth t (j * w + r + 1) : ℤ) - (sawtooth t (j * w + r) : ℤ)) =
      if (j * w + r) % (2 * m) < m then 1 else -1 at hstep
    by_cases hlt : (j * w) % (2 * m) < m
    · have hlt' : (j * w + r) % (2 * m) < m := hmod_same.mpr hlt
      simp only [hlt, hlt', ↓reduceIte] at hstep hih ⊢
      push_cast; linarith
    · have hlt' : ¬ ((j * w + r) % (2 * m) < m) := fun h => hlt (hmod_same.mp h)
      simp only [hlt, hlt', ↓reduceIte] at hstep hih ⊢
      push_cast; linarith

/-! ### Faber–Schauder Parameter Tower, Convexity of `P_0`, and Interpolated Farness of `P_1` -/

/-- Factorial denominator `K = (L! * 2^(L^2))!` dividing every nonzero minor determinant. -/
def fsK (L : ℕ) : ℕ := (L.factorial * 2 ^ (L ^ 2)).factorial

/-- Growth base `B = 256 * L^2 * K`. -/
def fsB (L : ℕ) : ℕ := 256 * L ^ 2 * fsK L

/-- Box half-width `A_t = (B * K)^(t + 1)` for level `t`. -/
def fsA (L t : ℕ) : ℕ := (fsB L * fsK L) ^ (t + 1)

/-- Scale `R_t = B^(t + 1) * K^L = A_t * K^(L - 1 - t)`. -/
def fsR (L t : ℕ) : ℕ := fsB L ^ (t + 1) * fsK L ^ L

/-- Uniform slope upper bound `2 * L * R_{L - 1}`. -/
def fsMaxSlope (L : ℕ) : ℕ := 2 * L * fsR L (L - 1)

/-- Scaled integer weight `u_t = v_t * K^(L - 1 - t)` for `t : Fin L`. -/
def fsU (L : ℕ) (v : Fin L → ℤ) (t : Fin L) : ℤ :=
  v t * ((fsK L : ℤ) ^ (L - 1 - t.val))

/-- Faber–Schauder function `f_v(x) = -∑_{t < L} u_t * S_t(x)` on `Fin (2^L + 1)`. -/
def fsFunc (L : ℕ) (v : Fin L → ℤ) : Fin (2 ^ L + 1) → ℝ := fun x =>
  -∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val x.val : ℝ)

/-- Linearly interpolated Faber–Schauder slice `(1 - α) * f_v(x) + α * f_v(x + 1)` on `Fin (2^L)`.
-/
def fsFuncInterp (L : ℕ) (v : Fin L → ℤ) (α : ℝ) : Fin (2 ^ L) → ℝ := fun x =>
  (1 - α) * fsFunc L v ⟨x.val, by omega⟩ + α * fsFunc L v ⟨x.val + 1, by omega⟩

/-- Support box of the convex distribution `P_0`: `v_t ∈ [A_t, 2 A_t)` for all `t : Fin L`. -/
def fsBox0 (L : ℕ) : Finset (Fin L → ℤ) :=
  Fintype.piFinset fun t : Fin L => Finset.Ico (fsA L t.val : ℤ) (2 * (fsA L t.val : ℤ))

/-- Support box of the `tStar`-th component of `P_1`: `v_{tStar} ∈ [-2 A_{tStar}, -A_{tStar})`,
and `v_t ∈ [A_t, 2 A_t)` for `t ≠ tStar`. -/
def fsBox1 (L : ℕ) (tStar : Fin L) : Finset (Fin L → ℤ) :=
  Fintype.piFinset fun t : Fin L =>
    if t = tStar then Finset.Ico (-(2 * (fsA L t.val : ℤ))) (-(fsA L t.val : ℤ))
    else Finset.Ico (fsA L t.val : ℤ) (2 * (fsA L t.val : ℤ))

/-- `fsK L` is always positive. -/
theorem fsK_pos (L : ℕ) : 0 < fsK L := Nat.factorial_pos _

/-- `fsB L` is positive for `L ≥ 1`. -/
theorem fsB_pos {L : ℕ} (hL : 1 ≤ L) : 0 < fsB L := by
  unfold fsB; have := fsK_pos L; positivity

/-- `fsA L t` is positive for `L ≥ 1`. -/
theorem fsA_pos {L : ℕ} (hL : 1 ≤ L) (t : ℕ) : 0 < fsA L t := by
  unfold fsA; have := fsB_pos hL; have := fsK_pos L; positivity

/-- `fsMaxSlope L` is positive for `L ≥ 1`. -/
theorem fsMaxSlope_pos {L : ℕ} (hL : 1 ≤ L) : 0 < fsMaxSlope L := by
  unfold fsMaxSlope fsR; have := fsB_pos hL; have := fsK_pos L; positivity

/-- Scaling identity `A_t * K^(L - 1 - t) = R_t`. -/
theorem fsR_eq {L t : ℕ} (ht : t < L) :
    fsA L t * fsK L ^ (L - 1 - t) = fsR L t := by
  unfold fsA fsR
  rw [mul_pow, mul_assoc, ← pow_add]
  have hexp : t + 1 + (L - 1 - t) = L := by omega
  rw [hexp]

/-- Recurrence `R_{t + 1} = B * R_t`. -/
theorem fsR_succ (L t : ℕ) : fsR L (t + 1) = fsB L * fsR L t := by
  unfold fsR; ring

/-- Monotonicity of `R_t` in `t`. -/
theorem fsR_mono {L : ℕ} (hL : 1 ≤ L) {a b : ℕ} (hab : a ≤ b) : fsR L a ≤ fsR L b := by
  unfold fsR
  have hB : 1 ≤ fsB L := fsB_pos hL
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB (by omega))

/-- Cardinality of `fsBox0 L`. -/
theorem fsBox0_card (L : ℕ) : (fsBox0 L).card = ∏ t : Fin L, fsA L t.val := by
  unfold fsBox0
  rw [Fintype.card_piFinset]
  refine prod_congr rfl fun t _ => ?_
  rw [Int.card_Ico]
  have : 2 * (fsA L t.val : ℤ) - (fsA L t.val : ℤ) = (fsA L t.val : ℤ) := by ring
  rw [this, Int.toNat_natCast]

/-- Every `fsBox1 L tStar` has the exact same cardinality as `fsBox0 L`. -/
theorem fsBox1_card (L : ℕ) (tStar : Fin L) : (fsBox1 L tStar).card = (fsBox0 L).card := by
  rw [fsBox0_card]
  unfold fsBox1
  rw [Fintype.card_piFinset]
  refine prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [Int.card_Ico]
    have : -(fsA L t.val : ℤ) - -(2 * (fsA L t.val : ℤ)) = (fsA L t.val : ℤ) := by ring
    rw [this, Int.toNat_natCast]
  · rw [Int.card_Ico]
    have : 2 * (fsA L t.val : ℤ) - (fsA L t.val : ℤ) = (fsA L t.val : ℤ) := by ring
    rw [this, Int.toNat_natCast]

/-- `fsBox0 L` is nonempty for `L ≥ 1`. -/
theorem fsBox0_card_pos {L : ℕ} (hL : 1 ≤ L) : 0 < (fsBox0 L).card := by
  rw [fsBox0_card]
  exact Finset.prod_pos fun t _ => fsA_pos hL t.val

/-- Membership characterization for `fsBox0 L`. -/
theorem mem_fsBox0_iff {L : ℕ} {v : Fin L → ℤ} :
    v ∈ fsBox0 L ↔
      ∀ t : Fin L, (fsA L t.val : ℤ) ≤ v t ∧ v t < 2 * (fsA L t.val : ℤ) := by
  rw [fsBox0, Fintype.mem_piFinset]
  exact forall_congr' fun t => Finset.mem_Ico

/-- Membership characterization for `fsBox1 L tStar`. -/
theorem mem_fsBox1_iff {L : ℕ} {tStar : Fin L} {v : Fin L → ℤ} :
    v ∈ fsBox1 L tStar ↔
      ∀ t : Fin L,
        if t = tStar then -(2 * (fsA L t.val : ℤ)) ≤ v t ∧ v t < -(fsA L t.val : ℤ)
        else (fsA L t.val : ℤ) ≤ v t ∧ v t < 2 * (fsA L t.val : ℤ) := by
  rw [fsBox1, Fintype.mem_piFinset]
  refine forall_congr' fun t => ?_
  split_ifs <;> exact Finset.mem_Ico

/-- Divisibility of `fsK L` by every positive integer up to `L! * 2^(L^2)`. -/
theorem dvd_fsK_of_le {L d : ℕ} (hd0 : 0 < d) (hd : d ≤ L.factorial * 2 ^ (L ^ 2)) :
    d ∣ fsK L :=
  Nat.dvd_factorial hd0 hd

/-- `L! * 2^(L^2) ≤ fsK L`. -/
theorem factorial_mul_pow_le_fsK (L : ℕ) : L.factorial * 2 ^ (L ^ 2) ≤ fsK L :=
  Nat.self_le_factorial _

/-- Lower bound `3 * (64 * L^2) * fsK L ≤ fsB L`. -/
theorem mul_fsK_le_fsB (L : ℕ) : 3 * (64 * L ^ 2) * fsK L ≤ fsB L := by
  unfold fsB; nlinarith

/-- Factorization `fsA L t = fsB L ^ (t + 1) * fsK L ^ (t + 1)`. -/
theorem fsA_eq_pow_mul_pow (L t : ℕ) : fsA L t = fsB L ^ (t + 1) * fsK L ^ (t + 1) := by
  unfold fsA; exact mul_pow _ _ _

/-- Factorization `fsR L t = fsB L ^ (t + 1) * fsK L ^ L`. -/
theorem fsR_eq_pow_mul_pow (L t : ℕ) : fsR L t = fsB L ^ (t + 1) * fsK L ^ L := by
  rw [fsR]

/-- Evaluation formula for `fsU`. -/
theorem fsU_apply (L : ℕ) (v : Fin L → ℤ) (t : Fin L) :
    fsU L v t = v t * ((fsK L : ℤ) ^ (L - 1 - t.val)) := by
  rw [fsU]

/-- Evaluation formula for `fsFunc`. -/
theorem fsFunc_apply (L : ℕ) (v : Fin L → ℤ) (x : Fin (2 ^ L + 1)) :
    fsFunc L v x = -∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val x.val : ℝ) := by
  rw [fsFunc]

/-- Unfolding lemma for `fsFuncInterp`. -/
theorem fsFuncInterp_apply (L : ℕ) (v : Fin L → ℤ) (α : ℝ) (x : Fin (2 ^ L)) :
    fsFuncInterp L v α x =
      (1 - α) * fsFunc L v ⟨x.val, by omega⟩ + α * fsFunc L v ⟨x.val + 1, by omega⟩ := by
  rw [fsFuncInterp]

/-- `fsFunc L v` vanishes at `0`. -/
theorem fsFunc_zero (L : ℕ) (v : Fin L → ℤ) : fsFunc L v ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  simp [fsFunc, sawtooth_zero]

/-- `fsFunc L v` vanishes at `2^L`. -/
theorem fsFunc_end (L : ℕ) (v : Fin L → ℤ) : fsFunc L v ⟨2 ^ L, Nat.lt_succ_self _⟩ = 0 := by
  unfold fsFunc
  have : ∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val (2 ^ L) : ℝ) = 0 :=
    sum_eq_zero fun t _ => by rw [sawtooth_pow_two_eq_zero t.isLt, Nat.cast_zero, mul_zero]
  rw [this, neg_zero]

/-- `fsFunc L` is additive in the integer coefficient vector `v`. -/
theorem fsFunc_add (L : ℕ) (v w : Fin L → ℤ) (x : Fin (2 ^ L + 1)) :
    fsFunc L (v + w) x = fsFunc L v x + fsFunc L w x := by
  unfold fsFunc fsU
  simp only [Pi.add_apply, add_mul, Int.cast_add, Int.cast_mul, sum_add_distrib, neg_add]

/-- Every `v ∈ fsBox0 L` satisfies `|v t| ≤ 2 * A_t` for all `t`. -/
theorem abs_le_two_fsA_of_mem_fsBox0 {L : ℕ} {v : Fin L → ℤ} (hv : v ∈ fsBox0 L) (t : Fin L) :
    |v t| ≤ 2 * (fsA L t.val : ℤ) := by
  have hvt := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv t)
  rw [abs_le]
  omega

/-- Every `v ∈ fsBox1 L tStar` satisfies `|v t| ≤ 2 * A_t` for all `t`. -/
theorem abs_le_two_fsA_of_mem_fsBox1 {L : ℕ} {tStar : Fin L} {v : Fin L → ℤ}
    (hv : v ∈ fsBox1 L tStar) (t : Fin L) : |v t| ≤ 2 * (fsA L t.val : ℤ) := by
  have hvt := Fintype.mem_piFinset.mp hv t
  split_ifs at hvt with ht
  · have h := Finset.mem_Ico.mp hvt
    rw [abs_le]; omega
  · have h := Finset.mem_Ico.mp hvt
    rw [abs_le]; omega

/-- Uniform Lipschitz bound `|Δ(fsFunc L v)| ≤ fsMaxSlope L` whenever `|v t| ≤ 2 * A_t`. -/
theorem fsFunc_slope_bound {L : ℕ} (hL : 1 ≤ L) {v : Fin L → ℤ}
    (hv : ∀ t : Fin L, |v t| ≤ 2 * (fsA L t.val : ℤ)) (i : Fin (2 ^ L + 1 - 1)) :
    |discreteDeriv (fsFunc L v) i| ≤ (fsMaxSlope L : ℝ) := by
  rw [discreteDeriv_apply]
  unfold fsFunc
  have hdiff :
      (-∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val (i.val + 1) : ℝ)) -
        (-∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val i.val : ℝ)) =
      ∑ t : Fin L, -(fsU L v t : ℝ) * ((sawtooth t.val (i.val + 1) : ℝ) -
        (sawtooth t.val i.val : ℝ)) := by
    rw [neg_sub_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => by ring
  rw [hdiff]
  have hterm : ∀ t : Fin L,
      |-(fsU L v t : ℝ) * ((sawtooth t.val (i.val + 1) : ℝ) - (sawtooth t.val i.val : ℝ))| ≤
        2 * (fsR L (L - 1) : ℝ) := by
    intro t
    have hstep_r : |(sawtooth t.val (i.val + 1) : ℝ) - (sawtooth t.val i.val : ℝ)| = 1 := by
      have hs := sawtooth_step t.val i.val
      have hsr : (sawtooth t.val (i.val + 1) : ℝ) - (sawtooth t.val i.val : ℝ) =
          if i.val % 2 ^ (t.val + 1) < 2 ^ t.val then 1 else -1 := by
        have hcast : ((sawtooth t.val (i.val + 1) : ℤ) - (sawtooth t.val i.val : ℤ) : ℝ) =
            ((if i.val % 2 ^ (t.val + 1) < 2 ^ t.val then (1 : ℤ) else -1) : ℝ) := by
          exact_mod_cast hs
        split_ifs at hcast ⊢ <;> push_cast at hcast ⊢ <;> linarith
      rw [hsr]; split_ifs <;> norm_num
    rw [abs_mul, abs_neg, hstep_r, mul_one]
    unfold fsU
    rw [Int.cast_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_natCast,
      abs_of_nonneg (show (0 : ℝ) ≤ (fsK L : ℝ) from Nat.cast_nonneg _)]
    have hv_r : |(v t : ℝ)| ≤ 2 * (fsA L t.val : ℝ) := by exact_mod_cast hv t
    have hR_le : (fsR L t.val : ℝ) ≤ (fsR L (L - 1) : ℝ) :=
      Nat.cast_le.mpr (fsR_mono hL (by omega))
    have hReq : (fsA L t.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) = (fsR L t.val : ℝ) := by
      exact_mod_cast fsR_eq t.isLt
    calc |(v t : ℝ)| * (fsK L : ℝ) ^ (L - 1 - t.val)
        ≤ (2 * (fsA L t.val : ℝ)) * (fsK L : ℝ) ^ (L - 1 - t.val) :=
          mul_le_mul_of_nonneg_right hv_r (by positivity)
      _ = 2 * ((fsA L t.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val)) := by ring
      _ = 2 * (fsR L t.val : ℝ) := by rw [hReq]
      _ ≤ 2 * (fsR L (L - 1) : ℝ) := by linarith
  calc |∑ t : Fin L, -(fsU L v t : ℝ) *
          ((sawtooth t.val (i.val + 1) : ℝ) - (sawtooth t.val i.val : ℝ))|
      ≤ ∑ t : Fin L, |-(fsU L v t : ℝ) *
          ((sawtooth t.val (i.val + 1) : ℝ) - (sawtooth t.val i.val : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin L, 2 * (fsR L (L - 1) : ℝ) := sum_le_sum fun t _ => hterm t
    _ = (L : ℝ) * (2 * (fsR L (L - 1) : ℝ)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (fsMaxSlope L : ℝ) := by unfold fsMaxSlope; push_cast; ring

/-- Every function `fsFunc L v` with `v ∈ fsBox0 L` (`L ≥ 5`) is convex on `Fin (2^L + 1)`. -/
theorem fsFunc_isConvex_of_mem_fsBox0 {L : ℕ} (hL : 5 ≤ L) {v : Fin L → ℤ}
    (hv : v ∈ fsBox0 L) : IsConvex (fsFunc L v) := by
  rw [isConvex_iff_monotone_discreteDeriv]
  have hstep_nonneg : ∀ (x : ℕ) (hx1 : 1 ≤ x) (hxmax : x < 2 ^ L),
      discreteDeriv (fsFunc L v) ⟨x - 1, by omega⟩ ≤ discreteDeriv (fsFunc L v) ⟨x, by omega⟩ := by
    intro x hx1 hxmax
    rw [discreteDeriv_apply, discreteDeriv_apply]
    have hx_sub : x - 1 + 1 = x := by omega
    have hfin_eq : (⟨x - 1 + 1, by omega⟩ : Fin (2 ^ L + 1)) = ⟨x, by omega⟩ := Fin.ext hx_sub
    rw [hfin_eq]
    have hex : ∃ j : ℕ, ¬ (2 ^ (j + 1) ∣ x) := by
      refine ⟨L - 1, fun hd => ?_⟩
      have hle : 2 ^ (L - 1 + 1) ≤ x := Nat.le_of_dvd (by omega) hd
      have : L - 1 + 1 = L := by omega
      rw [this] at hle; omega
    let k := Nat.find hex
    have hk_not : ¬ (2 ^ (k + 1) ∣ x) := Nat.find_spec hex
    have hk_lt : k < L := by
      have hle : k ≤ L - 1 := Nat.find_min' hex (fun hd => by
        have hle2 : 2 ^ (L - 1 + 1) ≤ x := Nat.le_of_dvd (by omega) hd
        have : L - 1 + 1 = L := by omega
        rw [this] at hle2; omega)
      omega
    have hk_dvd : 2 ^ k ∣ x := by
      cases hk0 : k with
      | zero => simp
      | succ k' =>
        have := Nat.find_min hex (show k' < k by omega)
        push Not at this
        exact this
    have hdd :
        (fsFunc L v ⟨x + 1, by omega⟩ - fsFunc L v ⟨x, by omega⟩) -
          (fsFunc L v ⟨x, by omega⟩ - fsFunc L v ⟨x - 1, by omega⟩) =
        ∑ t : Fin L, -(fsU L v t : ℝ) *
          (if 2 ^ (t.val + 1) ∣ x then (2 : ℝ) else if 2 ^ t.val ∣ x then -2 else 0) := by
      unfold fsFunc
      have hlin :
          ((-∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val (x + 1) : ℝ)) -
            (-∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val x : ℝ))) -
          ((-∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val x : ℝ)) -
            (-∑ t : Fin L, (fsU L v t : ℝ) * (sawtooth t.val (x - 1) : ℝ))) =
          ∑ t : Fin L, -(fsU L v t : ℝ) *
            (((sawtooth t.val (x + 1) : ℝ) - (sawtooth t.val x : ℝ)) -
              ((sawtooth t.val x : ℝ) - (sawtooth t.val (x - 1) : ℝ))) := by
        simp only [neg_sub_neg, ← sum_sub_distrib]
        refine sum_congr rfl fun t _ => by ring
      rw [hlin]
      refine sum_congr rfl fun t _ => ?_
      congr 1
      have hs := sawtooth_second_diff (t := t.val) hx1
      have hsr : (((sawtooth t.val (x + 1) : ℤ) - (sawtooth t.val x : ℤ)) -
            ((sawtooth t.val x : ℤ) - (sawtooth t.val (x - 1) : ℤ)) : ℝ) =
          ((if 2 ^ (t.val + 1) ∣ x then (2 : ℤ) else if 2 ^ t.val ∣ x then -2 else 0) : ℝ) := by
        exact_mod_cast hs
      split_ifs at hsr ⊢ <;> push_cast at hsr ⊢ <;> linarith
    have hterm_eq : ∀ t : Fin L,
        -(fsU L v t : ℝ) *
          (if 2 ^ (t.val + 1) ∣ x then (2 : ℝ) else if 2 ^ t.val ∣ x then -2 else 0) =
        if t.val = k then 2 * (fsU L v t : ℝ)
        else if t.val < k then -(2 * (fsU L v t : ℝ))
        else 0 := by
      intro t
      by_cases hteq : t.val = k
      · rw [hteq]
        simp only [hk_not, hk_dvd, ↓reduceIte]; ring
      · by_cases htlt : t.val < k
        · have hd1 : 2 ^ (t.val + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 htlt) hk_dvd
          simp only [hteq, htlt, hd1, ↓reduceIte]; ring
        · have hd2 : ¬ (2 ^ t.val ∣ x) := fun hd =>
            hk_not (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)
          have hd1 : ¬ (2 ^ (t.val + 1) ∣ x) := fun hd =>
            hd2 (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hd)
          simp only [hteq, htlt, hd1, hd2, ↓reduceIte, mul_zero]
    have hu_bounds : ∀ t : Fin L,
        (fsR L t.val : ℝ) ≤ (fsU L v t : ℝ) ∧ (fsU L v t : ℝ) ≤ 2 * (fsR L t.val : ℝ) := by
      intro t
      have hvt := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv t)
      have hReq : (fsA L t.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) = (fsR L t.val : ℝ) := by
        exact_mod_cast fsR_eq t.isLt
      have hvlo : (fsA L t.val : ℝ) ≤ (v t : ℝ) := by exact_mod_cast hvt.1
      have hvhi : (v t : ℝ) ≤ 2 * (fsA L t.val : ℝ) := by exact_mod_cast le_of_lt hvt.2
      unfold fsU
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      constructor
      · calc (fsR L t.val : ℝ) = (fsA L t.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) := hReq.symm
          _ ≤ (v t : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) :=
              mul_le_mul_of_nonneg_right hvlo (by positivity)
      · calc (v t : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val)
            ≤ (2 * (fsA L t.val : ℝ)) * (fsK L : ℝ) ^ (L - 1 - t.val) :=
              mul_le_mul_of_nonneg_right hvhi (by positivity)
          _ = 2 * ((fsA L t.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val)) := by ring
          _ = 2 * (fsR L t.val : ℝ) := by rw [hReq]
    have hsum_nonneg : 0 ≤ ∑ t : Fin L,
        (if t.val = k then 2 * (fsU L v t : ℝ)
        else if t.val < k then -(2 * (fsU L v t : ℝ))
        else 0) := by
      let kFin : Fin L := ⟨k, hk_lt⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ kFin)]
      simp only [kFin, ↓reduceIte]
      have hrest : ∑ t ∈ Finset.univ.erase kFin,
          (if t.val = k then 2 * (fsU L v t : ℝ)
          else if t.val < k then -(2 * (fsU L v t : ℝ))
          else 0) ≥ -(2 * (fsR L k : ℝ)) := by
        by_cases hk0 : k = 0
        · have hzero : ∑ t ∈ Finset.univ.erase kFin,
              (if t.val = k then 2 * (fsU L v t : ℝ)
              else if t.val < k then -(2 * (fsU L v t : ℝ))
              else 0) = 0 := sum_eq_zero fun t ht => by
            have hne : t.val ≠ k := fun h => (mem_erase.mp ht).1 (Fin.ext h)
            have hlt : ¬ (t.val < k) := by omega
            simp [hne, hlt]
          have hR0 : (0 : ℝ) ≤ (fsR L k : ℝ) := Nat.cast_nonneg _
          linarith
        · have hterm_ge : ∀ t ∈ Finset.univ.erase kFin,
              -(4 * (fsR L (k - 1) : ℝ)) ≤
                (if t.val = k then 2 * (fsU L v t : ℝ)
                else if t.val < k then -(2 * (fsU L v t : ℝ))
                else 0) := by
            intro t ht
            have hne : t.val ≠ k := fun h => (mem_erase.mp ht).1 (Fin.ext h)
            simp only [hne, ↓reduceIte]
            split_ifs with hlt
            · have hle := (hu_bounds t).2
              have hRm : (fsR L t.val : ℝ) ≤ (fsR L (k - 1) : ℝ) :=
                Nat.cast_le.mpr (fsR_mono (by omega) (by omega))
              linarith
            · have hR0 : (0 : ℝ) ≤ (fsR L (k - 1) : ℝ) := Nat.cast_nonneg _
              linarith
          have hsum_ge : ∑ _t ∈ Finset.univ.erase kFin, -(4 * (fsR L (k - 1) : ℝ)) ≤
              ∑ t ∈ Finset.univ.erase kFin, _ := sum_le_sum hterm_ge
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
            nsmul_eq_mul] at hsum_ge
          have hRk : (fsR L k : ℝ) = (fsB L : ℝ) * (fsR L (k - 1) : ℝ) := by
            have h1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [h1, fsR_succ]
            push_cast; ring
          have hB_ge : (4 * L : ℝ) ≤ (fsB L : ℝ) := by
            unfold fsB
            have hK1 : 1 ≤ fsK L := fsK_pos L
            have h1 : 4 * L ≤ 256 * L ^ 2 * fsK L := by nlinarith
            exact_mod_cast h1
          have hL1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L 1)
          have hR_nonneg : (0 : ℝ) ≤ (fsR L (k - 1) : ℝ) := Nat.cast_nonneg _
          nlinarith
      have huk := (hu_bounds kFin).1
      linarith
    have hdiff_nonneg : 0 ≤ (fsFunc L v ⟨x + 1, by omega⟩ - fsFunc L v ⟨x, by omega⟩) -
        (fsFunc L v ⟨x, by omega⟩ - fsFunc L v ⟨x - 1, by omega⟩) := by
      rw [hdd]
      simpa only [hterm_eq] using hsum_nonneg
    linarith
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij_val
  induction d generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    rw [this]
  | succ d ih =>
    have hj_prev : i.val + d < 2 ^ L + 1 - 1 := by have := j.isLt; omega
    have h1 := ih (j := ⟨i.val + d, hj_prev⟩) (by change i.val ≤ i.val + d; omega)
      (by dsimp; omega) (by dsimp)
    have h2 := hstep_nonneg (i.val + d + 1) (by omega) (by have := j.isLt; omega)
    have hfin1 : (⟨i.val + d + 1 - 1, by omega⟩ : Fin (2 ^ L + 1 - 1)) =
        ⟨i.val + d, hj_prev⟩ := Fin.ext (by simp)
    have hfin2 : (⟨i.val + d + 1, by omega⟩ : Fin (2 ^ L + 1 - 1)) = j :=
      Fin.ext (by dsimp; omega)
    rw [hfin1, hfin2] at h2
    exact le_trans h1 h2

/-- Pure real algebraic contradiction for a single inverted-tent triple with bounded noise. -/
private theorem fs_interp_triple_contradiction
    {w m U R r1 r2 r3 T1 T2 T3 e1 e2 e3 : ℝ}
    (hw_pos : 0 < w) (hw_eq : w = 16 * m) (hR_pos : 0 < R) (hRU : R ≤ U)
    (hr1_lo : 0 ≤ r1) (hr1_hi : r1 ≤ 4 * m)
    (hr2_lo : 6 * m ≤ r2) (hr2_hi : r2 ≤ 10 * m)
    (hr3_lo : 12 * m ≤ r3) (hr3_hi : r3 ≤ 16 * m)
    (hT1 : T1 = r1) (hT3 : T3 = w - r3) (hT2 : T2 = r2 ∨ T2 = w - r2)
    (he1 : |e1| ≤ R * w / 512) (he2 : |e2| ≤ R * w / 512) (he3 : |e3| ≤ R * w / 512)
    (hcv : ((U * T2 + e2) - (U * T1 + e1)) * (r3 - r2) ≤
      ((U * T3 + e3) - (U * T2 + e2)) * (r2 - r1)) : False := by
  have hm_pos : 0 < m := by linarith
  have hQ_ge : w ^ 2 / 16 ≤ (T2 - T1) * (r3 - r2) - (T3 - T2) * (r2 - r1) := by
    rw [hT1, hT3]
    rcases hT2 with hT2 | hT2 <;> rw [hT2]
    · have hident : (r2 - r1) * (r3 - r2) - (w - r3 - r2) * (r2 - r1) =
          (r2 - r1) * (2 * r3 - w) := by ring
      rw [hident, hw_eq]; nlinarith
    · have hident : (w - r2 - r1) * (r3 - r2) - (w - r3 - (w - r2)) * (r2 - r1) =
          (r3 - r2) * (w - 2 * r1) := by ring
      rw [hident, hw_eq]; nlinarith
  have hr21_pos : 0 < r2 - r1 := by linarith
  have hr32_pos : 0 < r3 - r2 := by linarith
  have hr21_le : r2 - r1 ≤ w := by linarith
  have hr32_le : r3 - r2 ≤ w := by linarith
  have h1 := abs_le.mp he1
  have h2 := abs_le.mp he2
  have h3 := abs_le.mp he3
  have hd21 : |e2 - e1| ≤ 2 * (R * w / 512) := by rw [abs_le]; constructor <;> linarith
  have hd32 : |e3 - e2| ≤ 2 * (R * w / 512) := by rw [abs_le]; constructor <;> linarith
  have hnoise_curv : |(e2 - e1) * (r3 - r2) - (e3 - e2) * (r2 - r1)| ≤
      4 * (R * w / 512) * w := by
    calc |(e2 - e1) * (r3 - r2) - (e3 - e2) * (r2 - r1)|
        ≤ |(e2 - e1) * (r3 - r2)| + |(e3 - e2) * (r2 - r1)| := abs_sub _ _
      _ = |e2 - e1| * (r3 - r2) + |e3 - e2| * (r2 - r1) := by
          rw [abs_mul, abs_mul, abs_of_pos hr32_pos, abs_of_pos hr21_pos]
      _ ≤ (2 * (R * w / 512)) * w + (2 * (R * w / 512)) * w := by
          have hA := mul_le_mul hd21 hr32_le hr32_pos.le (by positivity)
          have hB := mul_le_mul hd32 hr21_le hr21_pos.le (by positivity)
          linarith
      _ = 4 * (R * w / 512) * w := by ring
  have hnc := (abs_le.mp hnoise_curv).1
  have hmain : R * (w ^ 2 / 16) ≤ U * ((T2 - T1) * (r3 - r2) - (T3 - T2) * (r2 - r1)) :=
    mul_le_mul hRU hQ_ge (by positivity) (by linarith)
  have hcurv_le : U * ((T2 - T1) * (r3 - r2) - (T3 - T2) * (r2 - r1)) +
      ((e2 - e1) * (r3 - r2) - (e3 - e2) * (r2 - r1)) ≤ 0 := by linarith
  have hpos : 0 < R * w ^ 2 * (1 / 16 - 4 / 512) := by positivity
  linarith

/-- For every phase `α ∈ [0, 1]` and every `v ∈ fsBox1 L tStar` (`5 ≤ L`, `4 ≤ tStar.val`),
the linearly interpolated Faber–Schauder slice `fsFuncInterp L v α` on `Fin (2^L)` has Hamming
distance at least `2^L / 4` from every convex function on `Fin (2^L)`. -/
theorem fsFunc_interp_far_of_mem_fsBox1 {L : ℕ} (hL : 5 ≤ L) {tStar : Fin L}
    (htStar : 4 ≤ tStar.val) {v : Fin L → ℤ} (hv : v ∈ fsBox1 L tStar)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (g : Fin (2 ^ L) → ℝ) (hg : IsConvex g) :
    (2 ^ L : ℝ) / 4 ≤ ((Finset.univ.filter (fun x : Fin (2 ^ L) =>
      fsFuncInterp L v α x ≠ g x)).card : ℝ) := by
  classical
  set w := 2 ^ (tStar.val + 1)
  set m := 2 ^ (tStar.val - 3)
  set nBlk := 2 ^ (L - 1 - tStar.val)
  have hw_eq : w = 16 * m := by
    dsimp only [w, m]
    have : tStar.val + 1 = (tStar.val - 3) + 4 := by omega
    rw [this, pow_add]; ring
  have hprod_eq : nBlk * w = 2 ^ L := by
    dsimp only [nBlk, w]
    rw [← pow_add]
    have : (L - 1 - tStar.val) + (tStar.val + 1) = L := by omega
    rw [this]
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ 2 (by decide)
  have hu_tStar : (fsR L tStar.val : ℝ) ≤ -(fsU L v tStar : ℝ) := by
    have hvt := Finset.mem_Ico.mp (by
      have h := Fintype.mem_piFinset.mp hv tStar
      simpa only [↓reduceIte] using h)
    have hvhi : (v tStar : ℝ) ≤ -(fsA L tStar.val : ℝ) := by exact_mod_cast le_of_lt hvt.2
    have hReq : (fsA L tStar.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - tStar.val) =
        (fsR L tStar.val : ℝ) := by exact_mod_cast fsR_eq tStar.isLt
    unfold fsU
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have h1 : (v tStar : ℝ) * (fsK L : ℝ) ^ (L - 1 - tStar.val) ≤
        -(fsA L tStar.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - tStar.val) :=
      mul_le_mul_of_nonneg_right hvhi (by positivity)
    linarith
  have hlow_pt : ∀ x : ℕ,
      |∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val),
        -(fsU L v t : ℝ) * (sawtooth t.val x : ℝ)| ≤
      (fsR L tStar.val : ℝ) * (w : ℝ) / 512 := by
    intro x
    have hterm : ∀ t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val),
        |-(fsU L v t : ℝ) * (sawtooth t.val x : ℝ)| ≤
          (fsR L (tStar.val - 1) : ℝ) * (w : ℝ) := by
      intro t ht
      have htlt : t.val < tStar.val := (mem_filter.mp ht).2
      have htne : t ≠ tStar := fun heq => by rw [heq] at htlt; omega
      have hvt := Finset.mem_Ico.mp (by
        have h := Fintype.mem_piFinset.mp hv t
        simpa only [htne, ↓reduceIte] using h)
      have hv0 : (0 : ℝ) ≤ (v t : ℝ) := by
        have : (0 : ℤ) ≤ v t := le_trans (Int.natCast_nonneg _) hvt.1
        exact_mod_cast this
      have hvhi : (v t : ℝ) ≤ 2 * (fsA L t.val : ℝ) := by exact_mod_cast le_of_lt hvt.2
      have hReq : (fsA L t.val : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) = (fsR L t.val : ℝ) := by
        exact_mod_cast fsR_eq t.isLt
      have hR_le : (fsR L t.val : ℝ) ≤ (fsR L (tStar.val - 1) : ℝ) :=
        Nat.cast_le.mpr (fsR_mono (by omega) (by omega))
      have hs_le : (sawtooth t.val x : ℝ) ≤ (w : ℝ) / 2 := by
        have h1 : sawtooth t.val x ≤ 2 ^ t.val := sawtooth_le _ _
        have h2 : 2 * 2 ^ t.val ≤ w := by
          dsimp only [w]
          have : 2 * 2 ^ t.val = 2 ^ (t.val + 1) := by ring
          rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1r : (sawtooth t.val x : ℝ) ≤ (2 ^ t.val : ℝ) := by exact_mod_cast h1
        have h2r : 2 * (2 ^ t.val : ℝ) ≤ (w : ℝ) := by exact_mod_cast h2
        linarith
      rw [abs_mul, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ (sawtooth t.val x : ℝ) from Nat.cast_nonneg _)]
      unfold fsU
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        abs_of_nonneg (mul_nonneg hv0 (by positivity))]
      have hu_le : (v t : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) ≤ 2 * (fsR L (tStar.val - 1) : ℝ) := by
        calc (v t : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val)
            ≤ (2 * (fsA L t.val : ℝ)) * (fsK L : ℝ) ^ (L - 1 - t.val) :=
              mul_le_mul_of_nonneg_right hvhi (by positivity)
          _ = 2 * (fsR L t.val : ℝ) := by rw [mul_assoc, hReq]
          _ ≤ 2 * (fsR L (tStar.val - 1) : ℝ) := by linarith
      calc (v t : ℝ) * (fsK L : ℝ) ^ (L - 1 - t.val) * (sawtooth t.val x : ℝ)
          ≤ (2 * (fsR L (tStar.val - 1) : ℝ)) * ((w : ℝ) / 2) :=
            mul_le_mul hu_le hs_le (Nat.cast_nonneg _) (by positivity)
        _ = (fsR L (tStar.val - 1) : ℝ) * (w : ℝ) := by ring
    calc |∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val),
            -(fsU L v t : ℝ) * (sawtooth t.val x : ℝ)|
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val),
            |-(fsU L v t : ℝ) * (sawtooth t.val x : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val),
            (fsR L (tStar.val - 1) : ℝ) * (w : ℝ) := sum_le_sum hterm
      _ ≤ (L : ℝ) * ((fsR L (tStar.val - 1) : ℝ) * (w : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.filter (fun t : Fin L => t.val < tStar.val)).card : ℝ) ≤
              (L : ℝ) := by
            have := card_filter_le (Finset.univ : Finset (Fin L))
              (fun t : Fin L => t.val < tStar.val)
            rw [card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (fsR L tStar.val : ℝ) * (w : ℝ) / 512 := by
          have hRsucc : (fsR L tStar.val : ℝ) = (fsB L : ℝ) * (fsR L (tStar.val - 1) : ℝ) := by
            have h1 : tStar.val = (tStar.val - 1) + 1 := by omega
            conv_lhs => rw [h1, fsR_succ]
            push_cast; ring
          have hB_ge : 512 * (L : ℝ) ≤ (fsB L : ℝ) := by
            unfold fsB
            have hK1 : 1 ≤ fsK L := fsK_pos L
            have : 512 * L ≤ 256 * L ^ 2 * fsK L := by nlinarith
            exact_mod_cast this
          rw [hRsucc]
          have hnonneg : (0 : ℝ) ≤ (fsR L (tStar.val - 1) : ℝ) * (w : ℝ) := by positivity
          nlinarith
  let lowPart : ℕ → ℝ := fun u =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val),
      -(fsU L v t : ℝ) * (sawtooth t.val u : ℝ)
  let lowInterp : Fin (2 ^ L) → ℝ := fun x => (1 - α) * lowPart x.val + α * lowPart (x.val + 1)
  have hlow_interp : ∀ x : Fin (2 ^ L), |lowInterp x| ≤ (fsR L tStar.val : ℝ) * (w : ℝ) / 512 := by
    intro x
    dsimp only [lowInterp]
    calc |(1 - α) * lowPart x.val + α * lowPart (x.val + 1)|
        ≤ |(1 - α) * lowPart x.val| + |α * lowPart (x.val + 1)| := abs_add_le _ _
      _ = (1 - α) * |lowPart x.val| + α * |lowPart (x.val + 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
      _ ≤ (1 - α) * ((fsR L tStar.val : ℝ) * (w : ℝ) / 512) +
            α * ((fsR L tStar.val : ℝ) * (w : ℝ) / 512) :=
          add_le_add (mul_le_mul_of_nonneg_left (hlow_pt x.val) (by linarith))
            (mul_le_mul_of_nonneg_left (hlow_pt (x.val + 1)) hα0)
      _ = (fsR L tStar.val : ℝ) * (w : ℝ) / 512 := by ring
  let tentInterp : Fin (2 ^ L) → ℝ := fun x =>
    (1 - α) * (sawtooth tStar.val x.val : ℝ) + α * (sawtooth tStar.val (x.val + 1) : ℝ)
  -- Per-block disagreement lower bound: at least `4 * m` points in each block `j : Fin nBlk`.
  have hblk_disagree : ∀ j : Fin nBlk,
      4 * m ≤ (Finset.univ.filter (fun x : Fin (2 ^ L) =>
        j.val * w ≤ x.val ∧ x.val < (j.val + 1) * w ∧ fsFuncInterp L v α x ≠ g x)).card := by
    intro j
    have hjw_le : (j.val + 1) * w ≤ 2 ^ L := by
      have : j.val + 1 ≤ nBlk := j.isLt
      calc (j.val + 1) * w ≤ nBlk * w := Nat.mul_le_mul_right w this
        _ = 2 ^ L := hprod_eq
    let Lj : Finset (Fin (2 ^ L)) := Finset.univ.filter (fun x =>
      j.val * w ≤ x.val ∧ x.val < j.val * w + 4 * m)
    let Mj : Finset (Fin (2 ^ L)) := Finset.univ.filter (fun x =>
      j.val * w + 6 * m ≤ x.val ∧ x.val < j.val * w + 10 * m)
    let Rj : Finset (Fin (2 ^ L)) := Finset.univ.filter (fun x =>
      j.val * w + 12 * m ≤ x.val ∧ x.val < j.val * w + 16 * m)
    have hno_triple : ¬ (∃ x ∈ Lj, ∃ y ∈ Mj, ∃ z ∈ Rj,
        fsFuncInterp L v α x = g x ∧ fsFuncInterp L v α y = g y ∧
          fsFuncInterp L v α z = g z) := by
      rintro ⟨x, hx, y, hy, z, hz, hxg, hyg, hzg⟩
      have hxI := (mem_filter.mp hx).2
      have hyI := (mem_filter.mp hy).2
      have hzI := (mem_filter.mp hz).2
      have hxy : x < y := by change x.val < y.val; omega
      have hyz : y < z := by change y.val < z.val; omega
      have hcv_g := (isConvex_iff_mul.mp hg) x y z hxy hyz
      rw [← hxg, ← hyg, ← hzg] at hcv_g
      let hiSlope : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin L => tStar.val < t.val),
        -(fsU L v t : ℝ) *
          (if (j.val * w) % 2 ^ (t.val + 1) < 2 ^ t.val then (1 : ℝ) else -1)
      let hiConst : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin L => tStar.val < t.val),
        -(fsU L v t : ℝ) * (sawtooth t.val (j.val * w) : ℝ)
      -- Pointwise decomposition of `fsFunc L v` for any `u` in `[j * w, (j + 1) * w]`.
      have hfs_decomp : ∀ (u : Fin (2 ^ L + 1)), j.val * w ≤ u.val → u.val ≤ (j.val + 1) * w →
          fsFunc L v u =
            (hiConst + hiSlope * ((u.val : ℝ) - (j.val * w : ℕ))) +
            -(fsU L v tStar : ℝ) * (sawtooth tStar.val u.val : ℝ) + lowPart u.val := by
        intro u hlo hhi
        have hpart : (Finset.univ : Finset (Fin L)) =
            (Finset.univ.filter (fun t : Fin L => tStar.val < t.val)) ∪
            ({tStar} ∪ Finset.univ.filter (fun t : Fin L => t.val < tStar.val)) := by
          ext t; simp only [mem_univ, mem_union, mem_filter, mem_singleton, true_and, true_iff]
          rcases lt_trichotomy tStar.val t.val with h | h | h
          · left; exact h
          · right; left; exact Fin.ext h.symm
          · right; right; exact h
        have hd1 : Disjoint (Finset.univ.filter (fun t : Fin L => tStar.val < t.val))
            ({tStar} ∪ Finset.univ.filter (fun t : Fin L => t.val < tStar.val)) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (mem_filter.mp ht1).2
          rcases mem_union.mp ht2 with h2 | h2
          · rw [mem_singleton.mp h2] at h1; omega
          · have := (mem_filter.mp h2).2; omega
        have hd2 : Disjoint ({tStar} : Finset (Fin L))
            (Finset.univ.filter (fun t : Fin L => t.val < tStar.val)) := by
          rw [Finset.disjoint_singleton_left, mem_filter]; omega
        have hhigh : ∑ t ∈ Finset.univ.filter (fun t : Fin L => tStar.val < t.val),
            -(fsU L v t : ℝ) * (sawtooth t.val u.val : ℝ) =
            hiConst + hiSlope * ((u.val : ℝ) - (j.val * w : ℕ)) := by
          dsimp only [hiConst, hiSlope]
          rw [sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun t ht => ?_
          have ht_gt : tStar.val < t.val := (mem_filter.mp ht).2
          have hr_eq : u.val = j.val * w + (u.val - j.val * w) := by omega
          have hr_le : u.val - j.val * w ≤ w := by
            have : (j.val + 1) * w = j.val * w + w := by ring
            omega
          have haff := sawtooth_affine_on_block (j := j.val) ht_gt hr_le
          rw [← hr_eq] at haff
          have haff_r : (sawtooth t.val u.val : ℝ) = (sawtooth t.val (j.val * w) : ℝ) +
              (if (j.val * w) % 2 ^ (t.val + 1) < 2 ^ t.val then (1 : ℝ) else -1) *
                ((u.val : ℝ) - (j.val * w : ℕ)) := by
            have hcast : ((sawtooth t.val u.val : ℤ) : ℝ) =
                (((sawtooth t.val (j.val * w) : ℤ) +
                  (if (j.val * w) % 2 ^ (t.val + 1) < 2 ^ t.val then (1 : ℤ) else -1) *
                    ((u.val - j.val * w : ℕ) : ℤ)) : ℝ) := by exact_mod_cast haff
            rw [Nat.cast_sub hlo] at hcast
            split_ifs at hcast ⊢ <;> push_cast at hcast ⊢ <;> linarith
          rw [haff_r]; ring
        unfold fsFunc
        rw [← sum_neg_distrib]
        have hneg : ∀ t : Fin L, -((fsU L v t : ℝ) * (sawtooth t.val u.val : ℝ)) =
            -(fsU L v t : ℝ) * (sawtooth t.val u.val : ℝ) := fun t => by ring
        simp_rw [hneg]
        conv_lhs => rw [hpart, sum_union hd1, sum_union hd2, sum_singleton]
        rw [hhigh]; dsimp only [lowPart]; ring
      have hinterp_decomp : ∀ (u : Fin (2 ^ L)), j.val * w ≤ u.val → u.val < (j.val + 1) * w →
          fsFuncInterp L v α u =
            (hiConst + hiSlope * α + hiSlope * ((u.val : ℝ) - (j.val * w : ℕ))) +
            (-(fsU L v tStar : ℝ) * tentInterp u + lowInterp u) := by
        intro u hlo hhi
        rw [fsFuncInterp_apply,
          hfs_decomp ⟨u.val, by omega⟩ hlo (by dsimp; omega),
          hfs_decomp ⟨u.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        dsimp only [tentInterp, lowInterp]
        push_cast; ring
      let r1 : ℝ := (x.val : ℝ) + α - (j.val * w : ℕ)
      let r2 : ℝ := (y.val : ℝ) + α - (j.val * w : ℕ)
      let r3 : ℝ := (z.val : ℝ) + α - (j.val * w : ℕ)
      have hmod_r : ∀ u : ℕ, j.val * w ≤ u → u < j.val * w + w →
          u % w = u - j.val * w := by
        intro u hlo hhi
        have hdecomp : u = (u - j.val * w) + w * j.val := by ring_nf; omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hsaw_rise : ∀ u : ℕ, j.val * w ≤ u → u ≤ j.val * w + 8 * m →
          (sawtooth tStar.val u : ℝ) = (u : ℝ) - (j.val * w : ℕ) := by
        intro u hlo hhi
        unfold sawtooth
        rw [hmod_r u hlo (by omega)]
        rw [Nat.min_eq_left (by omega), Nat.cast_sub hlo]
      have hsaw_fall : ∀ u : ℕ, j.val * w + 8 * m ≤ u → u ≤ j.val * w + w →
          (sawtooth tStar.val u : ℝ) = (w : ℝ) - ((u : ℝ) - (j.val * w : ℕ)) := by
        intro u hlo hhi
        by_cases hend : u = j.val * w + w
        · have hdvd : 2 ^ (tStar.val + 1) ∣ u := by
            rw [hend]; exact ⟨j.val + 1, by dsimp only [w]; ring⟩
          have hs0 : sawtooth tStar.val u = 0 := by
            simp [sawtooth, Nat.mod_eq_zero_of_dvd hdvd]
          rw [hs0, Nat.cast_zero, hend]; push_cast; ring
        · unfold sawtooth
          rw [hmod_r u (by omega) (by omega)]
          rw [Nat.min_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hT1 : tentInterp x = r1 := by
        dsimp only [tentInterp, r1]
        rw [hsaw_rise x.val hxI.1 (by omega), hsaw_rise (x.val + 1) (by omega) (by omega)]
        push_cast; ring
      have hT3 : tentInterp z = (w : ℝ) - r3 := by
        dsimp only [tentInterp, r3]
        rw [hsaw_fall z.val (by omega) (by omega), hsaw_fall (z.val + 1) (by omega) (by omega)]
        push_cast; ring
      have hT2 : tentInterp y = r2 ∨ tentInterp y = (w : ℝ) - r2 := by
        by_cases hmid : y.val < j.val * w + 8 * m
        · left
          dsimp only [tentInterp, r2]
          rw [hsaw_rise y.val (by omega) (by omega), hsaw_rise (y.val + 1) (by omega) (by omega)]
          push_cast; ring
        · right
          dsimp only [tentInterp, r2]
          rw [hsaw_fall y.val (by omega) (by omega), hsaw_fall (y.val + 1) (by omega) (by omega)]
          push_cast; ring
      have hx_blk : j.val * w ≤ x.val ∧ x.val < (j.val + 1) * w := by
        have : (j.val + 1) * w = j.val * w + w := by ring
        omega
      have hy_blk : j.val * w ≤ y.val ∧ y.val < (j.val + 1) * w := by
        have : (j.val + 1) * w = j.val * w + w := by ring
        omega
      have hz_blk : j.val * w ≤ z.val ∧ z.val < (j.val + 1) * w := by
        have : (j.val + 1) * w = j.val * w + w := by ring
        omega
      rw [hinterp_decomp x hx_blk.1 hx_blk.2, hinterp_decomp y hy_blk.1 hy_blk.2,
        hinterp_decomp z hz_blk.1 hz_blk.2] at hcv_g
      have hcv_r :
          ((-(fsU L v tStar : ℝ) * tentInterp y + lowInterp y) -
            (-(fsU L v tStar : ℝ) * tentInterp x + lowInterp x)) * (r3 - r2) ≤
          ((-(fsU L v tStar : ℝ) * tentInterp z + lowInterp z) -
            (-(fsU L v tStar : ℝ) * tentInterp y + lowInterp y)) * (r2 - r1) := by
        have hd1 : (y.val : ℝ) - (x.val : ℝ) = r2 - r1 := by dsimp only [r1, r2]; ring
        have hd2 : (z.val : ℝ) - (y.val : ℝ) = r3 - r2 := by dsimp only [r2, r3]; ring
        rw [hd1, hd2] at hcv_g
        have hlin : (hiConst + hiSlope * α + hiSlope * ((y.val : ℝ) - (j.val * w : ℕ))) -
            (hiConst + hiSlope * α + hiSlope * ((x.val : ℝ) - (j.val * w : ℕ))) =
            hiSlope * (r2 - r1) := by dsimp only [r1, r2]; ring
        have hlin2 : (hiConst + hiSlope * α + hiSlope * ((z.val : ℝ) - (j.val * w : ℕ))) -
            (hiConst + hiSlope * α + hiSlope * ((y.val : ℝ) - (j.val * w : ℕ))) =
            hiSlope * (r3 - r2) := by dsimp only [r2, r3]; ring
        linarith
      have hR_pos : (0 : ℝ) < (fsR L tStar.val : ℝ) := by
        unfold fsR; have := fsB_pos (L := L) (by omega); have := fsK_pos L; positivity
      have hw_r : (w : ℝ) = 16 * (m : ℝ) := by exact_mod_cast hw_eq
      have hr1_lo : 0 ≤ r1 := by
        have : ((j.val * w : ℕ) : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast hxI.1
        dsimp only [r1]; linarith
      have hr1_hi : r1 ≤ 4 * (m : ℝ) := by
        have : x.val + 1 ≤ j.val * w + 4 * m := hxI.2
        have h1 : ((x.val + 1 : ℕ) : ℝ) ≤ ((j.val * w + 4 * m : ℕ) : ℝ) := by exact_mod_cast this
        dsimp only [r1]; push_cast at h1 ⊢; linarith
      have hr2_lo : 6 * (m : ℝ) ≤ r2 := by
        have h1 : ((j.val * w + 6 * m : ℕ) : ℝ) ≤ (y.val : ℝ) := by exact_mod_cast hyI.1
        dsimp only [r2]; push_cast at h1 ⊢; linarith
      have hr2_hi : r2 ≤ 10 * (m : ℝ) := by
        have : y.val + 1 ≤ j.val * w + 10 * m := hyI.2
        have h1 : ((y.val + 1 : ℕ) : ℝ) ≤ ((j.val * w + 10 * m : ℕ) : ℝ) := by exact_mod_cast this
        dsimp only [r2]; push_cast at h1 ⊢; linarith
      have hr3_lo : 12 * (m : ℝ) ≤ r3 := by
        have h1 : ((j.val * w + 12 * m : ℕ) : ℝ) ≤ (z.val : ℝ) := by exact_mod_cast hzI.1
        dsimp only [r3]; push_cast at h1 ⊢; linarith
      have hr3_hi : r3 ≤ 16 * (m : ℝ) := by
        have : z.val + 1 ≤ j.val * w + 16 * m := hzI.2
        have h1 : ((z.val + 1 : ℕ) : ℝ) ≤ ((j.val * w + 16 * m : ℕ) : ℝ) := by exact_mod_cast this
        dsimp only [r3]; push_cast at h1 ⊢; linarith
      exact fs_interp_triple_contradiction (by positivity) hw_r hR_pos hu_tStar
        hr1_lo hr1_hi hr2_lo hr2_hi hr3_lo hr3_hi hT1 hT3 hT2
        (hlow_interp x) (hlow_interp y) (hlow_interp z) hcv_r
    have hjw_expand : j.val * w + 16 * m ≤ 2 ^ L := by
      have : j.val * w + 16 * m = (j.val + 1) * w := by rw [hw_eq]; ring
      omega
    have hcardL : Lj.card = 4 * m := by
      dsimp only [Lj]; rw [card_filter_Ico_fin (by omega)]; omega
    have hcardM : Mj.card = 4 * m := by
      dsimp only [Mj]; rw [card_filter_Ico_fin (by omega)]; omega
    have hcardR : Rj.card = 4 * m := by
      dsimp only [Rj]; rw [card_filter_Ico_fin (by omega)]; omega
    by_cases hL_all : ∀ x ∈ Lj, fsFuncInterp L v α x ≠ g x
    · rw [← hcardL]
      refine card_le_card fun x hx => ?_
      have hxI := (mem_filter.mp hx).2
      have : (j.val + 1) * w = j.val * w + w := by ring
      exact mem_filter.mpr ⟨mem_univ _, hxI.1, by omega, hL_all x hx⟩
    · by_cases hM_all : ∀ y ∈ Mj, fsFuncInterp L v α y ≠ g y
      · rw [← hcardM]
        refine card_le_card fun y hy => ?_
        have hyI := (mem_filter.mp hy).2
        have : (j.val + 1) * w = j.val * w + w := by ring
        exact mem_filter.mpr ⟨mem_univ _, by omega, by omega, hM_all y hy⟩
      · have hR_all : ∀ z ∈ Rj, fsFuncInterp L v α z ≠ g z := by
          intro z hz hzg
          push Not at hL_all hM_all
          obtain ⟨x, hx, hxg⟩ := hL_all
          obtain ⟨y, hy, hyg⟩ := hM_all
          exact hno_triple ⟨x, hx, y, hy, z, hz, hxg, hyg, hzg⟩
        rw [← hcardR]
        refine card_le_card fun z hz => ?_
        have hzI := (mem_filter.mp hz).2
        have : (j.val + 1) * w = j.val * w + w := by ring
        exact mem_filter.mpr ⟨mem_univ _, by omega, by omega, hR_all z hz⟩
  let Dblk : Fin nBlk → Finset (Fin (2 ^ L)) := fun j =>
    Finset.univ.filter (fun x : Fin (2 ^ L) =>
      j.val * w ≤ x.val ∧ x.val < (j.val + 1) * w ∧ fsFuncInterp L v α x ≠ g x)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin nBlk)) Dblk := by
    intro j1 _ j2 _ hne
    change Disjoint (Dblk j1) (Dblk j2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2
    have h2 := (mem_filter.mp hx2).2
    have hne_val : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (j1.val + 1) * w ≤ j2.val * w := Nat.mul_le_mul_right w hlt
      omega
    · have : (j2.val + 1) * w ≤ j1.val * w := Nat.mul_le_mul_right w hgt
      omega
  have hsub_all : Finset.univ.biUnion Dblk ⊆
      Finset.univ.filter (fun x : Fin (2 ^ L) => fsFuncInterp L v α x ≠ g x) := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxj).2.2.2⟩
  have hcard_ge : nBlk * (4 * m) ≤
      (Finset.univ.filter (fun x : Fin (2 ^ L) => fsFuncInterp L v α x ≠ g x)).card := by
    calc nBlk * (4 * m) = ∑ _j : Fin nBlk, 4 * m := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin nBlk, (Dblk j).card := sum_le_sum fun j _ => hblk_disagree j
      _ = (Finset.univ.biUnion Dblk).card := (card_biUnion hdisj).symm
      _ ≤ (Finset.univ.filter (fun x : Fin (2 ^ L) => fsFuncInterp L v α x ≠ g x)).card :=
            card_le_card hsub_all
  have h4 : 4 * (nBlk * (4 * m)) = 2 ^ L := by
    calc 4 * (nBlk * (4 * m)) = nBlk * (16 * m) := by ring
      _ = nBlk * w := by rw [← hw_eq]
      _ = 2 ^ L := hprod_eq
  have hcard_r : ((nBlk * (4 * m) : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin (2 ^ L) => fsFuncInterp L v α x ≠ g x)).card : ℝ) := by
    exact_mod_cast hcard_ge
  have h4r : 4 * ((nBlk * (4 * m) : ℕ) : ℝ) = (2 ^ L : ℝ) := by exact_mod_cast h4
  linarith

/-- Every function `fsFunc L v` with `v ∈ fsBox1 L tStar` (`5 ≤ L`, `4 ≤ tStar.val`) has Hamming
distance at least `2^L / 4` from every convex function on `Fin (2^L + 1)`. -/
theorem fsFunc_far_of_mem_fsBox1 {L : ℕ} (hL : 5 ≤ L) {tStar : Fin L} (htStar : 4 ≤ tStar.val)
    {v : Fin L → ℤ} (hv : v ∈ fsBox1 L tStar) (g : Fin (2 ^ L + 1) → ℝ) (hg : IsConvex g) :
    (2 ^ L : ℝ) / 4 ≤ ((Finset.univ.filter (fun x : Fin (2 ^ L + 1) =>
      fsFunc L v x ≠ g x)).card : ℝ) := by
  classical
  let emb : Fin (2 ^ L) → Fin (2 ^ L + 1) := fun x => ⟨x.val, by omega⟩
  have hg' : IsConvex (g ∘ emb) := by
    rw [isConvex_iff_mul] at hg ⊢
    intro x y z hxy hyz
    exact hg (emb x) (emb y) (emb z) hxy hyz
  have hfar := fsFunc_interp_far_of_mem_fsBox1 hL htStar hv le_rfl zero_le_one (g ∘ emb) hg'
  have hcard_le : (Finset.univ.filter (fun x : Fin (2 ^ L) =>
        fsFuncInterp L v 0 x ≠ (g ∘ emb) x)).card ≤
      (Finset.univ.filter (fun x : Fin (2 ^ L + 1) => fsFunc L v x ≠ g x)).card := by
    calc (Finset.univ.filter (fun x : Fin (2 ^ L) =>
            fsFuncInterp L v 0 x ≠ (g ∘ emb) x)).card
        = ((Finset.univ.filter (fun x : Fin (2 ^ L) =>
            fsFuncInterp L v 0 x ≠ (g ∘ emb) x)).image emb).card :=
          (card_image_of_injective _
            (show Function.Injective emb from fun a b h =>
              Fin.ext (congrArg (Fin.val (n := 2 ^ L + 1)) h))).symm
      _ ≤ (Finset.univ.filter (fun x : Fin (2 ^ L + 1) => fsFunc L v x ≠ g x)).card := by
          refine card_le_card fun y hy => ?_
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          have hne := (mem_filter.mp hx).2
          rw [fsFuncInterp_apply] at hne
          simp only [sub_zero, one_mul, zero_mul, add_zero, Function.comp_apply] at hne
          exact mem_filter.mpr ⟨mem_univ _, hne⟩
  have hcast : ((Finset.univ.filter (fun x : Fin (2 ^ L) =>
        fsFuncInterp L v 0 x ≠ (g ∘ emb) x)).card : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin (2 ^ L + 1) => fsFunc L v x ≠ g x)).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

end Papers.arxiv_2110_13012
