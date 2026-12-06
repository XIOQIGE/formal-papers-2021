module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map

/-!
# Core Definitions for Auxiliary-Input Cryptography and Nonadaptive Black-Box Reductions

This module formalizes Definitions 1, 2, 3, 5, 6, 7, 9, 10, and 13, together with the
relativized definitions for Theorem 12 and the reusable infrastructure for nonadaptive
probabilistic polynomial-time oracle machines (`NonadaptiveOraclePPT`).
-/

public section

namespace Papers.lipics_itcs_2021_29

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Turing.MultiTapeTM

/-! ### Definition 1: Auxiliary-input function -/

/-- Definition 1: A (polynomial-time computable) auxiliary-input function (AIF) is a family
`f = {f_z : {0,1}^{n(|z|)} → {0,1}^{ℓ(|z|)}}_{z ∈ {0,1}*}` with monotone, polynomially-related,
polynomial-time computable length functions `n` and `ℓ` and a polynomial-time evaluator. -/
structure AuxInputFunction where
  /-- Input length `n(|z|)` as a function of the auxiliary-input length `|z|`. -/
  inputLen : ℕ → ℕ
  /-- Output length `ℓ(|z|)` as a function of the auxiliary-input length `|z|`. -/
  outputLen : ℕ → ℕ
  /-- Evaluation function `f_z(x)`. -/
  eval : List Bool → List Bool → List Bool
  /-- `eval` is computable in deterministic polynomial time. -/
  polyTime : ComputableInPolyTime (fun p : List Bool × List Bool => eval p.1 p.2)
    (encPair encBits encBits) encBits
  /-- `inputLen` is computable in unary polynomial time (hence polynomially bounded in `|z|`). -/
  inputLen_poly : ComputableInPolyTime inputLen encUnary encUnary
  /-- `outputLen` is computable in unary polynomial time (hence polynomially bounded in `|z|`). -/
  outputLen_poly : ComputableInPolyTime outputLen encUnary encUnary
  /-- `|z|` is polynomially bounded in `inputLen |z|` (polynomially-related condition). -/
  inputLen_polyRelated : ∃ c d : ℕ, ∀ k, k ≤ c * (inputLen k + 1) ^ d
  /-- `|z|` is polynomially bounded in `outputLen |z|` (polynomially-related condition). -/
  outputLen_polyRelated : ∃ c d : ℕ, ∀ k, k ≤ c * (outputLen k + 1) ^ d
  /-- Monotonicity of `inputLen` (standing convention in Section 2). -/
  inputLen_mono : Monotone inputLen
  /-- Monotonicity of `outputLen` (standing convention in Section 2). -/
  outputLen_mono : Monotone outputLen
  /-- Output length guarantee on inputs of length `inputLen |z|`. -/
  length_eval : ∀ z x : List Bool, x.length = inputLen z.length →
    (eval z x).length = outputLen z.length

/-- The input length of an AIF is polynomially bounded in the auxiliary-input length. -/
theorem AuxInputFunction.inputLen_le_poly (f : AuxInputFunction) :
    ∃ c d : ℕ, ∀ k, f.inputLen k ≤ c * (k + 1) ^ d := by
  obtain ⟨_, e, hdeg⟩ := f.inputLen_poly.exists_degree
  obtain ⟨c, hc⟩ := hdeg.2
  refine ⟨c, e, fun k => ?_⟩
  simpa [encUnary_apply] using hc k

/-- The output length of an AIF is polynomially bounded in the auxiliary-input length. -/
theorem AuxInputFunction.outputLen_le_poly (f : AuxInputFunction) :
    ∃ c d : ℕ, ∀ k, f.outputLen k ≤ c * (k + 1) ^ d := by
  obtain ⟨_, e, hdeg⟩ := f.outputLen_poly.exists_degree
  obtain ⟨c, hc⟩ := hdeg.2
  refine ⟨c, e, fun k => ?_⟩
  simpa [encUnary_apply] using hc k

/-- Concrete non-vacuity witness: a stretching AIF appending `false` to `x`. -/
noncomputable def stretchZeroAIF : AuxInputFunction where
  inputLen := id
  outputLen := fun k => k + 1
  eval := fun _ x => x ++ [false]
  polyTime := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encBits encBits)
    (ComputableInPolyTime.const [false])
  inputLen_poly := ComputableInPolyTime.id'
  outputLen_poly := ComputableInPolyTime.unary_succ
  inputLen_polyRelated := ⟨1, 1, fun k => by simp⟩
  outputLen_polyRelated := ⟨1, 1, fun k => by simp; omega⟩
  inputLen_mono := monotone_id
  outputLen_mono := fun _ _ h => Nat.add_le_add_right h 1
  length_eval := fun _ x hx => by simp [hx]

/-! ### Nonadaptive PPT oracle machines -/

/-- Sample independent answers from a randomized oracle `O : α → PMF β` on a list of queries. -/
@[expose] noncomputable def sampleAnswers {α β : Type} (O : α → PMF β) :
    List α → PMF (List β)
  | [] => PMF.pure []
  | q :: qs => (O q).bind fun b => (sampleAnswers O qs).map fun bs => b :: bs

@[simp] theorem sampleAnswers_nil {α β : Type} (O : α → PMF β) :
    sampleAnswers O [] = PMF.pure [] := rfl

@[simp] theorem sampleAnswers_cons {α β : Type} (O : α → PMF β) (q : α) (qs : List α) :
    sampleAnswers O (q :: qs) =
      (O q).bind fun b => (sampleAnswers O qs).map fun bs => b :: bs := rfl

theorem sampleAnswers_pure {α β : Type} (f : α → β) (qs : List α) :
    sampleAnswers (fun q => PMF.pure (f q)) qs = PMF.pure (qs.map f) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp [sampleAnswers, ih]

theorem sampleAnswers_congr {α β : Type} {O₁ O₂ : α → PMF β} {qs : List α}
    (h : ∀ q ∈ qs, O₁ q = O₂ q) :
    sampleAnswers O₁ qs = sampleAnswers O₂ qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [sampleAnswers]
    rw [h q (List.mem_cons_self ..), ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]

/-- A nonadaptive probabilistic polynomial-time oracle machine with query type `α` and answer
type `β`. Given input `x` and uniform coins `r` of length `coinPoly.eval x.length`, it computes
all queries `queryGen (x, r)` nonadaptively, obtains independent oracle answers `ans`, and
returns `combine ((x, r), ans)`. -/
structure NonadaptiveOraclePPT (α β : Type) (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) where
  /-- Polynomial number of random bits read by the reduction. -/
  coinPoly : Polynomial ℕ
  /-- Deterministic polynomial-time query generator. -/
  queryGen : List Bool × List Bool → List α
  /-- Deterministic polynomial-time post-processor combining `(x, r)` with oracle replies. -/
  combine : (List Bool × List Bool) × List β → Bool
  /-- `queryGen` runs in polynomial time. -/
  queryGen_polyTime :
    ComputableInPolyTime queryGen (encPair encBits encBits) (encList encA)
  /-- `combine` runs in polynomial time. -/
  combine_polyTime :
    ComputableInPolyTime combine
      (encPair (encPair encBits encBits) (encList encB)) encBool

/-- Output distribution of a nonadaptive PPT oracle machine `R` with oracle `O` on input `x`. -/
@[expose] noncomputable def NonadaptiveOraclePPT.eval {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (O : α → PMF β)
    (x : List Bool) : PMF Bool :=
  (BitString.uniformList (R.coinPoly.eval x.length)).bind fun r =>
    (sampleAnswers O (R.queryGen (x, r))).map fun ans => R.combine ((x, r), ans)

theorem NonadaptiveOraclePPT.eval_eq {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (O : α → PMF β)
    (x : List Bool) :
    R.eval O x =
      (BitString.uniformList (R.coinPoly.eval x.length)).bind fun r =>
        (sampleAnswers O (R.queryGen (x, r))).map fun ans => R.combine ((x, r), ans) := rfl

/-- `R` decides language `L` with error at most `1/3` given oracle `O`. -/
@[expose] def NonadaptiveOraclePPT.DecidesWithOracle {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) (O : α → PMF β)
    (L : Set (List Bool)) : Prop :=
  ∀ x : List Bool,
    (x ∈ L → (2 : ℝ) / 3 ≤ (R.eval O x true).toReal) ∧
    (x ∉ L → (2 : ℝ) / 3 ≤ (R.eval O x false).toReal)

private theorem length_le_encList_length {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, encList_cons, List.length_append]
    have hframe : 1 ≤ (Turing.MultiTapeTM.frame (enc a)).length := by
      simp [Turing.MultiTapeTM.frame]
    omega

private theorem mem_enc_length_le_encList_length {α : Type} (enc : α ↪ List Bool)
    {a : α} {l : List α} (ha : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [encList_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hframe : (enc a).length ≤ (Turing.MultiTapeTM.frame (enc a)).length := by
        simp [Turing.MultiTapeTM.frame]
        omega
      omega
    · exact le_trans (ih hmem) (Nat.le_add_left _ _)

private theorem polynomial_bound_exists (c d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, c * (n + 1) ^ d ≤ p.eval n := by
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun n => ?_⟩
  simp

private theorem polynomial_bound_of_poly (p : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ n, p.eval n ≤ c * (n + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨cp, dp, hp⟩ := ihp
    obtain ⟨cq, dq, hq⟩ := ihq
    refine ⟨cp + cq, max dp dq, fun n => ?_⟩
    rw [Polynomial.eval_add]
    have h1 : (n + 1) ^ dp ≤ (n + 1) ^ max dp dq :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have h2 : (n + 1) ^ dq ≤ (n + 1) ^ max dp dq :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    calc p.eval n + q.eval n
        ≤ cp * (n + 1) ^ dp + cq * (n + 1) ^ dq := Nat.add_le_add (hp n) (hq n)
      _ ≤ cp * (n + 1) ^ max dp dq + cq * (n + 1) ^ max dp dq :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (cp + cq) * (n + 1) ^ max dp dq := (Nat.add_mul cp cq _).symm
  | monomial k a =>
    refine ⟨a, k, fun n => ?_⟩
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) k)

/-- Polynomial bounds on the query count and encoded query length of a `NonadaptiveOraclePPT`. -/
theorem NonadaptiveOraclePPT.query_bounds {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB) :
    ∃ bound : Polynomial ℕ, ∀ x r : List Bool, r.length = R.coinPoly.eval x.length →
      (R.queryGen (x, r)).length ≤ bound.eval x.length ∧
      ∀ q ∈ R.queryGen (x, r), (encA q).length ≤ bound.eval x.length := by
  obtain ⟨_, e, hdeg⟩ := R.queryGen_polyTime.exists_degree
  obtain ⟨c, hc⟩ := hdeg.2
  obtain ⟨cp, dp, hcp⟩ := polynomial_bound_of_poly R.coinPoly
  let B : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.C (2 + cp + 3) * (Polynomial.X + 1) ^ (max 1 dp)) ^ e
  refine ⟨B, fun x r hr => ?_⟩
  have henc_pair : (encPair encBits encBits (x, r)).length ≤
      2 * x.length + 2 + r.length := by
    simp [encPair_apply, Turing.MultiTapeTM.frame, encBits_apply]
    omega
  have hlen_in : (encPair encBits encBits (x, r)).length + 1 ≤
      (2 + cp + 3) * (x.length + 1) ^ (max 1 dp) := by
    have h1 : x.length + 1 ≤ (x.length + 1) ^ (max 1 dp) :=
      Nat.le_self_pow (by omega) _
    have h2 : r.length ≤ cp * (x.length + 1) ^ (max 1 dp) := by
      rw [hr]
      exact le_trans (hcp x.length)
        (Nat.mul_le_mul_left cp (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
    have h3 : 1 ≤ (x.length + 1) ^ (max 1 dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc (encPair encBits encBits (x, r)).length + 1
        ≤ 2 * (x.length + 1) + r.length + 1 := by omega
      _ ≤ 2 * (x.length + 1) ^ (max 1 dp) + cp * (x.length + 1) ^ (max 1 dp) +
          3 * (x.length + 1) ^ (max 1 dp) := by
          have : 2 * (x.length + 1) ≤ 2 * (x.length + 1) ^ (max 1 dp) :=
            Nat.mul_le_mul_left 2 h1
          omega
      _ = (2 + cp + 3) * (x.length + 1) ^ (max 1 dp) := by ring
  have hmain : (encList encA (R.queryGen (x, r))).length ≤ B.eval x.length := by
    calc (encList encA (R.queryGen (x, r))).length
        ≤ c * ((encPair encBits encBits (x, r)).length + 1) ^ e := hc (x, r)
      _ ≤ c * ((2 + cp + 3) * (x.length + 1) ^ (max 1 dp)) ^ e :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen_in e)
      _ = B.eval x.length := by simp [B]
  exact ⟨le_trans (length_le_encList_length encA _) hmain,
    fun q hq => le_trans (mem_enc_length_le_encList_length encA hq) hmain⟩

private theorem list_zipIdx_succ {α : Type} (l : List α) (k : ℕ) :
    l.zipIdx (k + 1) = (l.zipIdx k).map fun p => (p.1, p.2 + 1) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons, ih]

private theorem eval_sampleAnswers_of_seeded {α β : Type} (O : α → PMF β)
    (evaluate : α → List Bool → β) (seedLen : ℕ) (qs : List α)
    (hO : ∀ q ∈ qs, O q = (BitString.uniformList seedLen).map (evaluate q)) :
    ∀ total : ℕ, qs.length * seedLen ≤ total →
      sampleAnswers O qs =
        (BitString.uniformList total).map (fun tape =>
          qs.zipIdx.map fun (q, i) =>
            evaluate q ((tape.drop (i * seedLen)).take seedLen)) := by
  induction qs with
  | nil =>
    intro total _
    simp only [sampleAnswers, List.zipIdx_nil, List.map_nil]
    exact (PMF.map_const (BitString.uniformList total) []).symm
  | cons q qs ih =>
    intro total htot
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at htot
    have hle : seedLen ≤ total := by omega
    have htail : qs.length * seedLen ≤ total - seedLen := by omega
    have hsplit : seedLen + (total - seedLen) = total := by omega
    simp only [sampleAnswers]
    rw [hO q (List.mem_cons_self ..),
      ih (fun q' hq' => hO q' (List.mem_cons_of_mem _ hq')) (total - seedLen) htail]
    rw [← hsplit, BitString.uniformList_add]
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun head hhead => ?_
    have hheadLen : head.length = seedLen := BitString.length_of_mem_support_uniformList hhead
    rw [Nat.add_sub_cancel_left]
    refine PMF.map_congr_on_support _ _ _ fun rest _ => ?_
    rw [List.zipIdx_cons, List.map_cons]
    simp only [Nat.zero_mul, List.drop_zero, List.take_left' hheadLen]
    congr 1
    rw [list_zipIdx_succ qs 0]
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun ⟨q', i⟩ _ => ?_
    have hdrop : (head ++ rest).drop ((i + 1) * seedLen) = rest.drop (i * seedLen) := by
      have : (i + 1) * seedLen = head.length + i * seedLen := by rw [hheadLen]; ring
      rw [this, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        List.nil_append, Nat.add_sub_cancel_left]
    rw [hdrop]

private theorem eval_pmf_to_acceptCount_true (V : List Bool × List Bool → Bool) (x : List Bool)
    (n : ℕ) :
    (((BitString.uniformList n).map (fun r => V (x, r))) true).toReal =
      (acceptCount V x n : ℝ) / (2 ^ n : ℝ) := by
  change (((PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn).map (fun r => V (x, r))
    true).toReal = _
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  have hsum : (∑ a : Fin n → Bool,
      if true = ((fun r => V (x, r)) ∘ List.ofFn) a then
        PMF.uniformOfFintype (Fin n → Bool) a
      else 0) =
      ((acceptCount V x n : ℕ) : ENNReal) * ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
    trans ∑ r : Fin n → Bool,
        if V (x, List.ofFn r) = true then ((2 ^ n : ℕ) : ENNReal)⁻¹ else 0
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Function.comp_apply]
      by_cases hv : V (x, List.ofFn r) = true
      · simp [hv, PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]
      · simp [hv, eq_comm]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
  calc _ = (((acceptCount V x n : ℕ) : ENNReal) * ((2 ^ n : ℕ) : ENNReal)⁻¹).toReal := by
        congr 1
        refine (Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl).trans hsum
    _ = (acceptCount V x n : ℝ) / (2 ^ n : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, div_eq_mul_inv]
        push_cast
        rfl

private theorem eval_pmf_to_acceptCount_false (V : List Bool × List Bool → Bool) (x : List Bool)
    (n : ℕ) :
    (((BitString.uniformList n).map (fun r => V (x, r))) false).toReal =
      1 - (acceptCount V x n : ℝ) / (2 ^ n : ℝ) := by
  rw [PMF.toReal_false_eq_one_sub, eval_pmf_to_acceptCount_true]

/-- If a nonadaptive PPT oracle machine `R` decides `L` given an oracle realized by a uniform
PPT algorithm `A`, then `L ∈ BPP encBits`. -/
theorem NonadaptiveOraclePPT.mem_BPP_of_isPPTOn {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (R : NonadaptiveOraclePPT α β encA encB)
    {A : α → ProbComp β} (hA : IsPPTOn encA encB A) {L : Set (List Bool)}
    (hdec : R.DecidesWithOracle (fun q => ProbComp.eval (A q)) L) :
    L ∈ BPP encBits := by
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hA.exists_total_seeded_evaluator
  obtain ⟨qBound, hqBound⟩ := R.query_bounds
  let seedPoly : Polynomial ℕ := Polynomial.C cA * (qBound + 1) ^ dA
  let totalPoly : Polynomial ℕ := R.coinPoly + qBound * seedPoly
  let V : List Bool × List Bool → Bool := fun (x, tape) =>
    let r := tape.take (R.coinPoly.eval x.length)
    let rest := tape.drop (R.coinPoly.eval x.length)
    let sLen := seedPoly.eval x.length
    let qs := R.queryGen (x, r)
    let ans := qs.zipIdx.map fun (q, i) => evalA q ((rest.drop (i * sLen)).take sLen)
    R.combine ((x, r), ans)
  have hV_poly : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have htape : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have hxlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.length encBool).comp hx
    have hcoin : ComputableInPolyTime
        (fun p : List Bool × List Bool => R.coinPoly.eval p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval R.coinPoly).comp hxlen
    have hsLen : ComputableInPolyTime
        (fun p : List Bool × List Bool => seedPoly.eval p.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval seedPoly).comp hxlen
    have hr : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.take (R.coinPoly.eval p.1.length))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput htape hcoin
    have hrest : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.drop (R.coinPoly.eval p.1.length))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput htape hcoin
    have hxr : ComputableInPolyTime
        (fun p : List Bool × List Bool => (p.1, p.2.take (R.coinPoly.eval p.1.length)))
        (encPair encBits encBits) (encPair encBits encBits) :=
      hx.prod hr
    have hqs : ComputableInPolyTime
        (fun p : List Bool × List Bool => R.queryGen (p.1, p.2.take (R.coinPoly.eval p.1.length)))
        (encPair encBits encBits) (encList encA) :=
      R.queryGen_polyTime.comp hxr
    have hzip : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (R.queryGen (p.1, p.2.take (R.coinPoly.eval p.1.length))).zipIdx)
        (encPair encBits encBits) (encList (encPair encA encUnary)) :=
      (ComputableInPolyTime.zipIdx encA).comp hqs
    have hpar : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (p.2.drop (R.coinPoly.eval p.1.length), seedPoly.eval p.1.length))
        (encPair encBits encBits) (encPair encBits encUnary) :=
      hrest.prod hsLen
    have hstep : ComputableInPolyTime
        (fun z : (List Bool × ℕ) × (α × ℕ) =>
          evalA z.2.1 ((z.1.1.drop (z.2.2 * z.1.2)).take z.1.2))
        (encPair (encPair encBits encUnary) (encPair encA encUnary)) encB := by
      have hz1 := ComputableInPolyTime.fst (encPair encBits encUnary) (encPair encA encUnary)
      have hz2 := ComputableInPolyTime.snd (encPair encBits encUnary) (encPair encA encUnary)
      have hrest' := (ComputableInPolyTime.fst encBits encUnary).comp hz1
      have hsLen' := (ComputableInPolyTime.snd encBits encUnary).comp hz1
      have hq' := (ComputableInPolyTime.fst encA encUnary).comp hz2
      have hi' := (ComputableInPolyTime.snd encA encUnary).comp hz2
      have hmul : ComputableInPolyTime
          (fun z : (List Bool × ℕ) × (α × ℕ) => z.2.2 * z.1.2)
          (encPair (encPair encBits encUnary) (encPair encA encUnary)) encUnary :=
        ComputableInPolyTime.unary_mul.comp (hi'.prod hsLen')
      have hslice : ComputableInPolyTime
          (fun z : (List Bool × ℕ) × (α × ℕ) => (z.1.1.drop (z.2.2 * z.1.2)).take z.1.2)
          (encPair (encPair encBits encUnary) (encPair encA encUnary)) encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hrest' hmul) hsLen'
      exact hevalA.comp (hq'.prod hslice)
    have hans : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (R.queryGen (p.1, p.2.take (R.coinPoly.eval p.1.length))).zipIdx.map fun (q, i) =>
            evalA q (((p.2.drop (R.coinPoly.eval p.1.length)).drop
              (i * seedPoly.eval p.1.length)).take (seedPoly.eval p.1.length)))
        (encPair encBits encBits) (encList encB) :=
      ComputableInPolyTime.mapWith hstep hpar hzip
    exact R.combine_polyTime.comp (hxr.prod hans)
  refine ⟨totalPoly, V, hV_poly, fun x => ?_⟩
  have hdist : R.eval (fun q => ProbComp.eval (A q)) x =
      (BitString.uniformList (totalPoly.eval x.length)).map (fun tape => V (x, tape)) := by
    have hsplit : totalPoly.eval x.length =
        R.coinPoly.eval x.length + qBound.eval x.length * seedPoly.eval x.length := by
      simp [totalPoly]
    rw [hsplit, BitString.uniformList_add, NonadaptiveOraclePPT.eval]
    simp only [PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hrLen : r.length = R.coinPoly.eval x.length :=
      BitString.length_of_mem_support_uniformList hr
    obtain ⟨hql, hqenc⟩ := hqBound x r hrLen
    have hO : ∀ q ∈ R.queryGen (x, r),
        ProbComp.eval (A q) = (BitString.uniformList (seedPoly.eval x.length)).map (evalA q) := by
      intro q hq
      apply hlawA q (seedPoly.eval x.length)
      simp only [seedPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one]
      exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (Nat.add_le_add_right (hqenc q hq) 1) dA)
    rw [eval_sampleAnswers_of_seeded _ evalA (seedPoly.eval x.length) (R.queryGen (x, r)) hO
      (qBound.eval x.length * seedPoly.eval x.length) (Nat.mul_le_mul_right _ hql)]
    simp only [PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun rest _ => ?_
    simp only [V, List.take_left' hrLen, List.drop_left' hrLen]
  have hpos : (0 : ℝ) < (2 ^ totalPoly.eval x.length : ℝ) := by positivity
  constructor
  · intro hx
    rw [boundedErrorAt_true_iff]
    have h23 := (hdec x).1 hx
    rw [hdist, eval_pmf_to_acceptCount_true] at h23
    have hmul : (2 : ℝ) * (2 ^ totalPoly.eval x.length : ℝ) ≤
        3 * (acceptCount V x (totalPoly.eval x.length) : ℝ) := by
      have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpos).mp h23
      linarith
    exact_mod_cast hmul
  · intro hx
    rw [boundedErrorAt_false_iff]
    have h23 := (hdec x).2 hx
    rw [hdist, eval_pmf_to_acceptCount_false] at h23
    have hmul : (3 : ℝ) * (acceptCount V x (totalPoly.eval x.length) : ℝ) ≤
        (2 ^ totalPoly.eval x.length : ℝ) := by
      have h13 : (acceptCount V x (totalPoly.eval x.length) : ℝ) /
          (2 ^ totalPoly.eval x.length : ℝ) ≤ 1 / 3 := by linarith
      have := (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)).mp h13
      linarith
    exact_mod_cast hmul

/-! ### Definition 2 & Definition 3: AIPRG and nonadaptive BB reduction -/

/-- Definition 2 (advantage condition): Randomized oracle `O` `γ`-distinguishes AIF `G` if for
all auxiliary inputs `z`, its distinguishing advantage between `G_z(U_{n(|z|)})` and
`U_{ℓ(|z|)}` is at least `γ(n(|z|))`. -/
@[expose] def DistinguishesAIF (G : AuxInputFunction) (γ : ℕ → ℝ)
    (O : List Bool × List Bool → PMF Bool) : Prop :=
  ∀ z : List Bool,
    γ (G.inputLen z.length) ≤
      |(((BitString.uniformList (G.inputLen z.length)).bind fun x =>
          O (z, G.eval z x)) true).toReal -
       (((BitString.uniformList (G.outputLen z.length)).bind fun y =>
          O (z, y)) true).toReal|

/-- Definition 2: `G` is an auxiliary-input pseudorandom generator (AIPRG) if `ℓ(|z|) > n(|z|)`
and no uniform PPT algorithm `(1/p)`-distinguishes `G` for any positive polynomial `p`. -/
@[expose] def IsAIPRG (G : AuxInputFunction) : Prop :=
  (∀ k, G.inputLen k < G.outputLen k) ∧
  ∀ p : Polynomial ℕ, (∀ n, 0 < p.eval n) →
    ∀ A : List Bool × List Bool → ProbComp Bool,
      IsPPTOn (encPair encBits encBits) encBool A →
      ¬ DistinguishesAIF G (fun n => 1 / ((p.eval n : ℕ) : ℝ)) (fun q => ProbComp.eval (A q))

/-- Definition 3: There is a nonadaptive black-box reduction from `L` to distinguishing `G` if
for every positive polynomial `p`, there is a nonadaptive PPT oracle machine `R` that decides
`L` with error at most `1/3` given any oracle `(1/p)`-distinguishing `G`. -/
@[expose] def HasNonadaptiveBBReductionToDistinguish (L : Set (List Bool))
    (G : AuxInputFunction) : Prop :=
  ∀ p : Polynomial ℕ, (∀ n, 0 < p.eval n) →
    ∃ R : NonadaptiveOraclePPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool,
      ∀ O : List Bool × List Bool → PMF Bool,
        DistinguishesAIF G (fun n => 1 / ((p.eval n : ℕ) : ℝ)) O →
        R.DecidesWithOracle O L

/-! ### Definition 5, Definition 6, Definition 7: OWF and AIOWF -/

/-- Inversion success probability of oracle `O` on function `fn` with uniform `inLen`-bit input,
requiring the output to be a preimage of length `inLen`. -/
@[expose] noncomputable def invertSuccessProb (fn : List Bool → List Bool) (inLen : ℕ)
    (O : List Bool → PMF (List Bool)) : ℝ :=
  (((BitString.uniformList inLen).bind fun x =>
    (O (fn x)).map fun x' => decide (x'.length = inLen ∧ fn x' = fn x)) true).toReal

theorem invertSuccessProb_eq (fn : List Bool → List Bool) (inLen : ℕ)
    (O : List Bool → PMF (List Bool)) :
    invertSuccessProb fn inLen O =
      (((BitString.uniformList inLen).bind fun x =>
        (O (fn x)).map fun x' => decide (x'.length = inLen ∧ fn x' = fn x)) true).toReal := rfl

/-- Definition 5: A polynomial-time computable family `f = {f_n : {0,1}^{s(n)} → {0,1}^{ℓ(n)}}`
is an (i.o.-)one-way function (OWF) if there is a positive polynomial `p` such that every
uniform PPT algorithm fails to invert `f_n` with probability at least `1/p(n)` for infinitely
many `n`. -/
structure IsIOOneWayFunction (s l : Polynomial ℕ)
    (f : ℕ → List Bool → List Bool) : Prop where
  /-- `f` is computable in polynomial time given `(1^n, x)`. -/
  polyTime : ComputableInPolyTime (fun p : ℕ × List Bool => f p.1 p.2)
    (encPair encUnary encBits) encBits
  /-- Output length guarantee on inputs of length `s(n)`. -/
  length_eq : ∀ n x, x.length = s.eval n → (f n x).length = l.eval n
  /-- Infinitely-often weak one-wayness against uniform PPT adversaries. -/
  hard : ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    ∀ A : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits A →
      ∀ N : ℕ, ∃ n ≥ N,
        (1 : ℝ) / ((p.eval n : ℕ) : ℝ) ≤
          1 - invertSuccessProb (f n) (s.eval n) (fun y => ProbComp.eval (A n y))

/-- Definition 6 (inversion condition): Randomized oracle `O` `γ`-inverts AIF `f` if for every
auxiliary input `z`, it inverts `f_z(U_{n(|z|)})` with probability at least `γ(n(|z|))`. -/
@[expose] def InvertsAIF (f : AuxInputFunction) (γ : ℕ → ℝ)
    (O : List Bool × List Bool → PMF (List Bool)) : Prop :=
  ∀ z : List Bool,
    γ (f.inputLen z.length) ≤
      invertSuccessProb (f.eval z) (f.inputLen z.length) (fun y => O (z, y))

/-- Definition 6: `f` is an auxiliary-input one-way function (AIOWF) if there is a positive
polynomial `p` such that no uniform PPT algorithm `(1 - 1/p)`-inverts `f`. -/
@[expose] def IsAIOWF (f : AuxInputFunction) : Prop :=
  ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    ∀ A : List Bool × List Bool → ProbComp (List Bool),
      IsPPTOn (encPair encBits encBits) encBits A →
      ¬ InvertsAIF f (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ)) (fun q => ProbComp.eval (A q))

/-- Definition 7: `R` is a nonadaptive black-box reduction from `L` to `(1 - 1/p)`-inverting
AIF `f`. -/
@[expose] def IsNonadaptiveBBReductionToInvert (L : Set (List Bool))
    (f : AuxInputFunction) (p : Polynomial ℕ)
    (R : NonadaptiveOraclePPT (List Bool × List Bool) (List Bool)
      (encPair encBits encBits) encBits) : Prop :=
  ∀ O : List Bool × List Bool → PMF (List Bool),
    InvertsAIF f (fun n => 1 - 1 / ((p.eval n : ℕ) : ℝ)) O →
    R.DecidesWithOracle O L

/-! ### Definition 9, Definition 10, Definition 13: AIHSG and HSG -/

/-- The trivial avoidance limit `τ = 1 - |fn({0,1}^{inLen})| / 2^{outLen}`. -/
@[expose] noncomputable def trivialLimit (fn : List Bool → List Bool)
    (inLen outLen : ℕ) : ℝ :=
  1 - ((Finset.univ.image fun x : Fin inLen → Bool => fn (List.ofFn x)).card : ℝ) /
    (2 ^ outLen : ℝ)

theorem trivialLimit_eq (fn : List Bool → List Bool) (inLen outLen : ℕ) :
    trivialLimit fn inLen outLen =
      1 - ((Finset.univ.image fun x : Fin inLen → Bool => fn (List.ofFn x)).card : ℝ) /
        (2 ^ outLen : ℝ) := rfl

/-- Definition 9 (avoiding condition): Randomized oracle `O` `γ`-avoids AIF `G` if for all `z`,
`O(z, G_z(x))` outputs `false` with probability `≥ 2/3` for every `x ∈ {0,1}^{n(|z|)}`, and
the fraction of `y ∈ {0,1}^{ℓ(|z|)}` where `Pr[O(z, y) = true] ≥ 2/3` is at least
`min(γ(n(|z|)), τ_z)`. -/
@[expose] def AvoidsAIF (G : AuxInputFunction) (γ : ℕ → ℝ)
    (O : List Bool × List Bool → PMF Bool) : Prop :=
  ∀ z : List Bool,
    (∀ x : List Bool, x.length = G.inputLen z.length →
      (2 : ℝ) / 3 ≤ (O (z, G.eval z x) false).toReal) ∧
    min (γ (G.inputLen z.length))
      (trivialLimit (G.eval z) (G.inputLen z.length) (G.outputLen z.length)) ≤
      (((BitString.uniformList (G.outputLen z.length)).map fun y =>
        decide ((2 : ℝ) / 3 ≤ (O (z, y) true).toReal)) true).toReal

/-- Definition 9: `G` is a `γ`-secure auxiliary-input hitting set generator (AIHSG). -/
@[expose] def IsAIHSG (G : AuxInputFunction) (γ : ℕ → ℝ) : Prop :=
  (∀ k, G.inputLen k < G.outputLen k) ∧
  ∀ A : List Bool × List Bool → ProbComp Bool,
    IsPPTOn (encPair encBits encBits) encBool A →
    ¬ AvoidsAIF G (fun n => 1 - γ n) (fun q => ProbComp.eval (A q))

/-- Definition 10: `R` is a nonadaptive black-box reduction from `L` to `(1 - γ)`-avoiding
AIF `G`. -/
@[expose] def IsNonadaptiveBBReductionToAvoid (L : Set (List Bool))
    (G : AuxInputFunction) (γ : ℕ → ℝ)
    (R : NonadaptiveOraclePPT (List Bool × List Bool) Bool
      (encPair encBits encBits) encBool) : Prop :=
  ∀ O : List Bool × List Bool → PMF Bool,
    AvoidsAIF G (fun n => 1 - γ n) O →
    R.DecidesWithOracle O L

/-- Definition 13 (avoiding condition for a standard HSG): Randomized oracle `O` `γ`-avoids
`G : {0,1}^n → {0,1}^{ℓ(n)}` for all sufficiently large `n`. -/
@[expose] def AvoidsHSG (G : List Bool → List Bool) (outLen : ℕ → ℕ) (γ : ℕ → ℝ)
    (O : List Bool → PMF Bool) : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀,
    (∀ x : List Bool, x.length = n → (2 : ℝ) / 3 ≤ (O (G x) false).toReal) ∧
    min (γ n) (trivialLimit G n (outLen n)) ≤
      (((BitString.uniformList (outLen n)).map fun y =>
        decide ((2 : ℝ) / 3 ≤ (O y true).toReal)) true).toReal

/-- Definition 13: `G : {0,1}^n → {0,1}^{ℓ(n)}` is a `γ`-secure hitting set generator (HSG). -/
@[expose] def IsHSG (G : List Bool → List Bool) (outLen : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ComputableInPolyTime G encBits encBits ∧
  (∀ n, n < outLen n) ∧
  (∀ x, (G x).length = outLen x.length) ∧
  ∀ A : List Bool → ProbComp Bool,
    IsPPTOn encBits encBool A →
    ¬ AvoidsHSG G outLen γ (fun y => ProbComp.eval (A y))

/-! ### Relativized definitions for Theorem 12 -/

/-- Output distribution of a probabilistic oracle computation run against a language oracle
`O : Set (List Bool)`. -/
@[expose] noncomputable def runWithLanguageOracle {β : Type} (O : Set (List Bool))
    (prog : WordOracleComp Unit β) : PMF β :=
  (ProbOracleComp.runWith (fun q (_ : Unit) => PMF.pure (languageOracle O q, ())) prog ()).map
    Prod.fst

theorem runWithLanguageOracle_eq {β : Type} (O : Set (List Bool))
    (prog : WordOracleComp Unit β) :
    runWithLanguageOracle O prog =
      (ProbOracleComp.runWith (fun q (_ : Unit) => PMF.pure (languageOracle O q, ())) prog ()).map
        Prod.fst := rfl

/-- An auxiliary-input function computable in deterministic polynomial time relative to an
oracle language `O`. -/
structure RelAuxInputFunction (O : Set (List Bool)) where
  /-- Input length `n(|z|)`. -/
  inputLen : ℕ → ℕ
  /-- Output length `ℓ(|z|)`. -/
  outputLen : ℕ → ℕ
  /-- Evaluation function `f^O_z(x)`. -/
  eval : List Bool → List Bool → List Bool
  /-- `eval` is computable in deterministic polynomial time relative to `O`. -/
  polyTime : ComputableInPolyTimeWithOracle O (fun p : List Bool × List Bool => eval p.1 p.2)
    (encPair encBits encBits) encBits
  /-- `inputLen` is computable in unary polynomial time. -/
  inputLen_poly : ComputableInPolyTime inputLen encUnary encUnary
  /-- `outputLen` is computable in unary polynomial time. -/
  outputLen_poly : ComputableInPolyTime outputLen encUnary encUnary
  /-- `|z|` is polynomially bounded in `inputLen |z|`. -/
  inputLen_polyRelated : ∃ c d : ℕ, ∀ k, k ≤ c * (inputLen k + 1) ^ d
  /-- `|z|` is polynomially bounded in `outputLen |z|`. -/
  outputLen_polyRelated : ∃ c d : ℕ, ∀ k, k ≤ c * (outputLen k + 1) ^ d
  /-- Monotonicity of `inputLen`. -/
  inputLen_mono : Monotone inputLen
  /-- Monotonicity of `outputLen`. -/
  outputLen_mono : Monotone outputLen
  /-- Output length guarantee on inputs of length `inputLen |z|`. -/
  length_eval : ∀ z x : List Bool, x.length = inputLen z.length →
    (eval z x).length = outputLen z.length

/-- Relativized AIOWF relative to oracle language `O`. -/
@[expose] def IsRelAIOWF (O : Set (List Bool)) (f : RelAuxInputFunction O) : Prop :=
  ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    ∀ A : List Bool × List Bool → WordOracleComp Unit (List Bool),
      IsOraclePPTOn (encPair encBits encBits) encBits A →
      ¬ ∀ z : List Bool,
        1 - 1 / ((p.eval (f.inputLen z.length) : ℕ) : ℝ) ≤
          invertSuccessProb (f.eval z) (f.inputLen z.length)
            (fun y => runWithLanguageOracle O (A (z, y)))

/-- Relativized (i.o.-)OWF relative to oracle language `O`. -/
structure IsRelIOOneWayFunction (O : Set (List Bool))
    (s l : Polynomial ℕ) (f : ℕ → List Bool → List Bool) : Prop where
  /-- `f` is computable in polynomial time relative to `O`. -/
  polyTime : ComputableInPolyTimeWithOracle O (fun p : ℕ × List Bool => f p.1 p.2)
    (encPair encUnary encBits) encBits
  /-- Output length guarantee on inputs of length `s(n)`. -/
  length_eq : ∀ n x, x.length = s.eval n → (f n x).length = l.eval n
  /-- Infinitely-often weak one-wayness against uniform oracle-PPT adversaries relative to `O`. -/
  hard : ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧
    ∀ A : ℕ × List Bool → WordOracleComp Unit (List Bool),
      IsOraclePPTOn (encPair encUnary encBits) encBits A →
      ∀ N : ℕ, ∃ n ≥ N,
        (1 : ℝ) / ((p.eval n : ℕ) : ℝ) ≤
          1 - invertSuccessProb (f n) (s.eval n)
            (fun y => runWithLanguageOracle O (A (n, y)))

end Papers.lipics_itcs_2021_29
