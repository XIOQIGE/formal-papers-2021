module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense `Max-2-CSP` Sampling Engine (`arXiv:2110.11851`, Section 4 / Theorem 4.1)

This module formalizes the `MaxTwoCSP` carrier, its exact complement bridge to
`UniqueGamesInstance`, and the block-sequential-sample-greedy algorithm with martingale
orthogonality and expected-loss analysis powering **Theorem 4.1**
(`\label{T:Maxversion}`, Karpinski–Schudy 2009 Thm 7, `main.tex:879–883`), exported in
`Papers.arxiv_2110_11851.PTAS`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph
/-! ### Max-2-CSP Carrier and Bridge to `UniqueGamesInstance` -/

section MaxTwoCSPDefs

/-- A symmetric binary constraint satisfaction problem (`Max-2-CSP`) on `n` variables with alphabet
`Fin q`. Each unordered pair `{u, v}` (`u ≠ v`) carries constraint `P u v (x u) (x v)`. -/
@[ext]
structure MaxTwoCSP (n q : ℕ) where
  /-- Binary predicate `P u v a b` indicating satisfaction of edge `{u, v}` by labels `(a, b)`. -/
  P : Fin n → Fin n → Fin q → Fin q → Bool
  /-- Symmetry of the binary predicate across ordered endpoints. -/
  symm : ∀ u v a b, P u v a b = P v u b a

/-- Ordered-pair satisfaction count `2 * satVal`: number of ordered distinct pairs `(u, v)`
satisfied by `x`. -/
def MaxTwoCSP.orderedSatVal {n q : ℕ} (I : MaxTwoCSP n q) (x : Fin n → Fin q) : ℕ :=
  ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, if I.P u v (x u) (x v) then 1 else 0

/-- Number of unordered edges `{u, v}` in `K_n` satisfied by `x`. -/
def MaxTwoCSP.satVal {n q : ℕ} (I : MaxTwoCSP n q) (x : Fin n → Fin q) : ℕ :=
  ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => I.P u v (x u) (x v), fun u v => I.symm u v (x u) (x v)⟩ e = true).card

theorem MaxTwoCSP.twice_satVal_eq_orderedSatVal {n q : ℕ} (I : MaxTwoCSP n q) (x : Fin n → Fin q) :
    2 * I.satVal x = I.orderedSatVal x := by
  classical
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ I.P u v (x u) (x v) = true
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [I.symm]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hdeg : ∀ u : Fin n, H.degree u =
      ∑ v ∈ Finset.univ.erase u, if I.P u v (x u) (x v) then 1 else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext v
    simp [H, ne_comm]
  have hedge : H.edgeFinset =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => I.P u v (x u) (x v), fun u v => I.symm u v (x u) (x v)⟩ e = true := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [H, mem_edgeFinset]
  have hhs := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hhs
  rw [hedge] at hhs
  exact hhs.symm

/-- Maximum number of satisfied constraints over all assignments `x : Fin n → Fin q`. -/
def MaxTwoCSP.maxOptVal {n q : ℕ} (I : MaxTwoCSP n q) : ℕ :=
  Finset.univ.sup fun x : Fin n → Fin q => I.satVal x

theorem MaxTwoCSP.le_maxOptVal {n q : ℕ} (I : MaxTwoCSP n q) (x : Fin n → Fin q) :
    I.satVal x ≤ I.maxOptVal :=
  Finset.le_sup (f := fun x => I.satVal x) (Finset.mem_univ x)

theorem MaxTwoCSP.exists_max_optimal {n q : ℕ} [NeZero q] (I : MaxTwoCSP n q) :
    ∃ x : Fin n → Fin q, I.satVal x = I.maxOptVal := by
  have hne : (Finset.univ : Finset (Fin n → Fin q)).Nonempty :=
    ⟨fun _ => ⟨0, NeZero.pos q⟩, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x => I.satVal x) hne
  refine ⟨x, le_antisymm (I.le_maxOptVal x) ?_⟩
  exact Finset.sup_le fun y _ => hx y (Finset.mem_univ y)

theorem MaxTwoCSP.satVal_le_card_edges {n q : ℕ} (I : MaxTwoCSP n q) (x : Fin n → Fin q) :
    I.satVal x ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
  unfold MaxTwoCSP.satVal
  exact Finset.card_filter_le _ _

/-- View a complete-graph `UniqueGamesInstance` on `Fin n` with alphabet `Fin q` as a
`MaxTwoCSP n q` (`\UGCMax`, `main.tex:873–874`). -/
def UniqueGamesInstance.toMaxTwoCSP {n q : ℕ}
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q)) : MaxTwoCSP n q where
  P u v a b := decide (b = I.π u v a)
  symm u v a b := by
    simp only [decide_eq_decide]
    rw [I.π_symm u v, eq_comm]
    exact (Equiv.eq_symm_apply _).symm

theorem UniqueGamesInstance.toMaxTwoCSP_satVal_add_unsatCount {n q : ℕ}
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q)) (x : Fin n → Fin q) :
    I.toMaxTwoCSP.satVal x + I.unsatCount x = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
  have hsat : I.toMaxTwoCSP.satVal x = (I.satEdges x).card := by
    unfold MaxTwoCSP.satVal
    congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter, UniqueGamesInstance.mem_satEdges,
        UniqueGamesInstance.satisfiesSym2_mk]
      simp [UniqueGamesInstance.toMaxTwoCSP]
  rw [hsat, UniqueGamesInstance.unsatCount_eq_card_unsatEdges, ← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, UniqueGamesInstance.mem_satEdges,
      UniqueGamesInstance.mem_unsatEdges]
    by_cases hs : I.SatisfiesSym2 x e <;> simp [hs]
  · rw [Finset.disjoint_left]
    intro e h1 h2
    exact (I.mem_unsatEdges x e |>.mp h2).2 (I.mem_satEdges x e |>.mp h1).2

theorem UniqueGamesInstance.toMaxTwoCSP_maxOptVal_add_optVal {n q : ℕ} [NeZero q]
    (I : UniqueGamesInstance (Fin n) (⊤ : SimpleGraph (Fin n)) (Fin q)) :
    I.toMaxTwoCSP.maxOptVal + I.optVal = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
  obtain ⟨x_max, hmax⟩ := I.toMaxTwoCSP.exists_max_optimal
  obtain ⟨x_min, hmin⟩ := I.exists_optimal
  have h1 := I.toMaxTwoCSP_satVal_add_unsatCount x_max
  have h2 := I.toMaxTwoCSP_satVal_add_unsatCount x_min
  have hle1 : I.optVal ≤ I.unsatCount x_max := I.optVal_le x_max
  have hle2 : I.toMaxTwoCSP.satVal x_min ≤ I.toMaxTwoCSP.maxOptVal := I.toMaxTwoCSP.le_maxOptVal _
  omega

end MaxTwoCSPDefs

/-! ### Theorem 4.1: Unconditional Dense `Max-2-CSP` Additive Approximation Algorithm -/

section KarpinskiSchudy

/-- Explicit block count `B = max 1 ⌈12 / τ⌉₊`. -/
noncomputable def ksNumBlocks (τ : ℝ) : ℕ := max 1 ⌈12 / τ⌉₊

/-- Explicit per-block / future seed sample size `s = max 1 ⌈(48 * q / τ)^2⌉₊`. -/
noncomputable def ksSampleSize (q : ℕ) (τ : ℝ) : ℕ := max 1 ⌈(48 * (q : ℝ) / τ) ^ 2⌉₊

/-- Explicit evaluation sample count `m_eval = max 1 ⌈8 * (s * log q + 4) / τ^2⌉₊`. -/
noncomputable def ksEvalSamples (q : ℕ) (τ : ℝ) : ℕ :=
  max 1 ⌈8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2⌉₊

/-- Sample space for the block-sequential-sample-greedy `Max-2-CSP` algorithm:
future seed `R`, per-block past samples `S`, and pair-evaluation sample `T`. -/
abbrev KSSample (n B s m_eval : ℕ) : Type :=
  (Fin s → Fin n) × (Fin B → Fin s → Fin n) × (Fin m_eval → Fin n × Fin n)

/-- Deterministic argmax over `Fin q` (tie-breaking by smallest index). -/
def argmaxFin {q : ℕ} (hq : 0 < q) (score : Fin q → ℕ) : Fin q :=
  (List.finRange q).foldl (fun best a => if score best < score a then a else best) ⟨0, hq⟩

private theorem score_le_argmaxFin {q : ℕ} (hq : 0 < q) (score : Fin q → ℕ) (a : Fin q) :
    score a ≤ score (argmaxFin hq score) := by
  have hfold : ∀ (l : List (Fin q)) (init : Fin q),
      score init ≤ score (l.foldl (fun b c => if score b < score c then c else b) init) ∧
      ∀ x ∈ l, score x ≤ score (l.foldl (fun b c => if score b < score c then c else b) init) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons]
      let next := if score init < score y then y else init
      have h1 : score init ≤ score next := by dsimp only [next]; split_ifs <;> omega
      have h2 : score y ≤ score next := by dsimp only [next]; split_ifs <;> omega
      obtain ⟨hih1, hih2⟩ := ih next
      refine ⟨h1.trans hih1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h2.trans hih1
      · exact hih2 x hmem
  exact (hfold (List.finRange q) ⟨0, hq⟩).2 a (List.mem_finRange a)

/-- Raw integer score for vertex `v` taking label `a` at block `b`, given past sample labels
`prev` (for blocks `c < b`) and future seed `(R, y)`. -/
def ksVertexScore {n q B s : ℕ} (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) (S : Fin B → Fin s → Fin n)
    (b : ℕ) (prev : ∀ c : Fin B, c.val < b → Fin s → Fin q) (v : Fin n) (a : Fin q) : ℕ :=
  (∑ c : Fin B, if hc : c.val < b then
      ∑ j : Fin s, if (S c j).val % B = c.val ∧ I.P v (S c j) a (prev c hc j) then 1 else 0
    else 0) +
  (∑ j : Fin s, if b < (R j).val % B ∧ I.P v (R j) a (y j) then 1 else 0)

/-- Greedy label chosen for vertex `v` in block `b`. -/
def ksGreedyLabel {n q B s : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) (S : Fin B → Fin s → Fin n)
    (b : ℕ) (prev : ∀ c : Fin B, c.val < b → Fin s → Fin q) (v : Fin n) : Fin q :=
  argmaxFin hq (ksVertexScore I R y S b prev v)

/-- Inductively compute the greedy labels on the past samples `S c j` for all `c < b`. -/
def ksPastLabels {n q B s : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) (S : Fin B → Fin s → Fin n) :
    (b : ℕ) → ∀ c : Fin B, c.val < b → Fin s → Fin q
  | 0, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | b + 1, c, _hc, j =>
      if hlt : c.val < b then
        ksPastLabels hq I R y S b c hlt j
      else
        ksGreedyLabel hq I R y S b (ksPastLabels hq I R y S b) (S c j)

/-- Candidate assignment `x^{(y)} : Fin n → Fin q` induced by seed guess `y : Fin s → Fin q`. -/
def ksCandidateAssign {n q B s : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) (S : Fin B → Fin s → Fin n) (v : Fin n) : Fin q :=
  let b := v.val % B
  ksGreedyLabel hq I R y S b (ksPastLabels hq I R y S b) v

/-- Empirical pair-evaluation count for candidate `y` on sampled pairs `T`. -/
def ksEvalScore {n q B s m_eval : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (S : Fin B → Fin s → Fin n) (T : Fin m_eval → Fin n × Fin n)
    (y : Fin s → Fin q) : ℕ :=
  let x := ksCandidateAssign hq I R y S
  ∑ i : Fin m_eval,
    if (T i).1 ≠ (T i).2 ∧ I.P (T i).1 (T i).2 (x (T i).1) (x (T i).2) then 1 else 0

/-- Winning guess `y* : Fin s → Fin q` selected by maximizing `ksEvalScore` over all `q^s`
guesses. -/
noncomputable def ksBestGuess {n q B s m_eval : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (S : Fin B → Fin s → Fin n) (T : Fin m_eval → Fin n × Fin n) :
    Fin s → Fin q := by
  classical
  have hne : (Finset.univ : Finset (Fin s → Fin q)).Nonempty :=
    ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _⟩
  exact (Finset.exists_max_image Finset.univ (ksEvalScore hq I R S T) hne).choose

theorem ksEvalScore_le_bestGuess {n q B s m_eval : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (S : Fin B → Fin s → Fin n) (T : Fin m_eval → Fin n × Fin n)
    (y : Fin s → Fin q) :
    ksEvalScore hq I R S T y ≤ ksEvalScore hq I R S T (ksBestGuess hq I R S T) := by
  classical
  have hne : (Finset.univ : Finset (Fin s → Fin q)).Nonempty :=
    ⟨fun _ => ⟨0, hq⟩, Finset.mem_univ _⟩
  exact (Finset.exists_max_image Finset.univ (ksEvalScore hq I R S T) hne).choose_spec.2
    y (Finset.mem_univ y)

/-- **Randomized block-sequential-sample-greedy algorithm for `Max-2-CSP`** (Theorem 4.1):
given a random draw `ω = (R, S, T)` from `KSSample n B s m_eval`, returns `x^{(y*)}`. -/
noncomputable def maxTwoCSPSampleAlgo {n q : ℕ} (hq : 0 < q) (τ : ℝ) (I : MaxTwoCSP n q)
    (ω : KSSample n (ksNumBlocks τ) (ksSampleSize q τ) (ksEvalSamples q τ)) : Fin n → Fin q :=
  if 1 ≤ τ then fun _ => ⟨0, hq⟩
  else ksCandidateAssign hq I ω.1 (ksBestGuess hq I ω.1 ω.2.1 ω.2.2) ω.2.1

/-- Explicit constraint-evaluation step count of `maxTwoCSPSampleAlgo`:
`q^s * (B * s + 2 * m_eval) * q * (B * s + s) + n * q * (B * s + s)` when `τ < 1`. -/
noncomputable def maxTwoCSPSteps (n q : ℕ) (τ : ℝ) : ℕ :=
  if 1 ≤ τ then 1
  else
    let B := ksNumBlocks τ
    let s := ksSampleSize q τ
    let m := ksEvalSamples q τ
    q ^ s * (B * s + 2 * m) * q * (B * s + s) + n * q * (B * s + s)

private theorem le_rpow_two_two_mul {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 : ℝ) ^ (2 * x) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) he_half
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := Real.add_one_le_exp (Real.log 2 * (2 * x))
  nlinarith

private theorem ks_rpow_combine {q s : ℕ} {X C τ : ℝ} (hqR : (1 : ℝ) ≤ q) (hX1 : 1 ≤ X)
    (hs_le : (s : ℝ) ≤ X) (hC : (2 * (q : ℝ) + 16) * X ≤ C / τ ^ 2) :
    (q : ℝ) ^ s * (10 * X ^ 6) ≤ (2 : ℝ) ^ (C / τ ^ 2) := by
  have hqs_le : (q : ℝ) ^ s ≤ (2 : ℝ) ^ (2 * (q : ℝ) * X) := by
    have hq2 : (q : ℝ) ≤ (2 : ℝ) ^ (2 * (q : ℝ)) := le_rpow_two_two_mul (by positivity)
    have h1 : (q : ℝ) ^ s ≤ ((2 : ℝ) ^ (2 * (q : ℝ))) ^ s :=
      pow_le_pow_left₀ (by positivity) hq2 s
    have h2 : ((2 : ℝ) ^ (2 * (q : ℝ))) ^ s = (2 : ℝ) ^ (2 * (q : ℝ) * (s : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : (2 : ℝ) ^ (2 * (q : ℝ) * (s : ℝ)) ≤ (2 : ℝ) ^ (2 * (q : ℝ) * X) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hs_le (by positivity))
    exact h1.trans (h2 ▸ h3)
  have h10X6 : 10 * X ^ 6 ≤ (2 : ℝ) ^ (16 * X) := by
    have h10 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 * X) := by
      have h24 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      exact h24.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hX6 : X ^ 6 ≤ (2 : ℝ) ^ (12 * X) := by
      have hX2 : X ≤ (2 : ℝ) ^ (2 * X) := le_rpow_two_two_mul (by positivity)
      have h1 : X ^ 6 ≤ ((2 : ℝ) ^ (2 * X)) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) hX2 6
      have h2 : ((2 : ℝ) ^ (2 * X)) ^ (6 : ℕ) = (2 : ℝ) ^ (12 * X) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      exact h2 ▸ h1
    have hmul : 10 * X ^ 6 ≤ (2 : ℝ) ^ (4 * X) * (2 : ℝ) ^ (12 * X) :=
      mul_le_mul h10 hX6 (by positivity) (Real.rpow_nonneg (by norm_num) _)
    have hadd : (2 : ℝ) ^ (4 * X) * (2 : ℝ) ^ (12 * X) = (2 : ℝ) ^ (16 * X) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    exact hadd ▸ hmul
  have hmul2 : (q : ℝ) ^ s * (10 * X ^ 6) ≤ (2 : ℝ) ^ (2 * (q : ℝ) * X) * (2 : ℝ) ^ (16 * X) :=
    mul_le_mul hqs_le h10X6 (by positivity) (Real.rpow_nonneg (by norm_num) _)
  have hadd2 : (2 : ℝ) ^ (2 * (q : ℝ) * X) * (2 : ℝ) ^ (16 * X) =
      (2 : ℝ) ^ ((2 * (q : ℝ) + 16) * X) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hexp_le : (2 : ℝ) ^ ((2 * (q : ℝ) + 16) * X) ≤ (2 : ℝ) ^ (C / τ ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hC
  exact hmul2.trans (hadd2 ▸ hexp_le)

private theorem ks_params_le {q : ℕ} (hq : 0 < q) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let A : ℝ := 5000 * ((q : ℝ) + 2) ^ 2
    (ksNumBlocks τ : ℝ) ≤ 14 / τ ^ 2 ∧
    (ksSampleSize q τ : ℝ) ≤ A / τ ^ 2 ∧
    (ksEvalSamples q τ : ℝ) ≤ 20 * A * (q : ℝ) / τ ^ 4 := by
  intro A
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
  have hτ4_le1 : τ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (τ ^ 2)]
  have h1_le_inv2 : 1 ≤ 1 / τ ^ 2 := by rw [one_le_div (by positivity)]; exact hτ2_le1
  have hA1 : 1 ≤ A := by dsimp only [A]; nlinarith
  have hB_le : (ksNumBlocks τ : ℝ) ≤ 14 / τ ^ 2 := by
    unfold ksNumBlocks
    rw [Nat.cast_max, Nat.cast_one]
    have h12 : (⌈12 / τ⌉₊ : ℝ) < 12 / τ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h12' : 12 / τ ≤ 12 / τ ^ 2 := by rw [div_le_div_iff₀ hτ0 (by positivity)]; nlinarith
    have h14 : (14 : ℝ) / τ ^ 2 = 12 / τ ^ 2 + 2 * (1 / τ ^ 2) := by ring
    exact max_le (by linarith) (by linarith)
  have hs_le : (ksSampleSize q τ : ℝ) ≤ A / τ ^ 2 := by
    unfold ksSampleSize
    dsimp only [A]
    rw [Nat.cast_max, Nat.cast_one]
    have hceil : (⌈(48 * (q : ℝ) / τ) ^ 2⌉₊ : ℝ) < (48 * (q : ℝ) / τ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsq : (48 * (q : ℝ) / τ) ^ 2 = 2304 * (q : ℝ) ^ 2 / τ ^ 2 := by ring
    have hle2 : (48 * (q : ℝ) / τ) ^ 2 + 1 ≤ 5000 * ((q : ℝ) + 2) ^ 2 / τ ^ 2 := by
      rw [hsq, show (1 : ℝ) = τ ^ 2 / τ ^ 2 by field_simp, ← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hle1 : (1 : ℝ) ≤ 5000 * ((q : ℝ) + 2) ^ 2 / τ ^ 2 := by
      rw [one_le_div (by positivity)]; nlinarith
    exact max_le hle1 (hceil.le.trans hle2)
  have hlogq : Real.log (q : ℝ) ≤ (q : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hm_le : (ksEvalSamples q τ : ℝ) ≤ 20 * A * (q : ℝ) / τ ^ 4 := by
    unfold ksEvalSamples
    rw [Nat.cast_max, Nat.cast_one]
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
    have hceil : (⌈8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2⌉₊ : ℝ) <
        8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hnum : (ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4 ≤ (A * (q : ℝ) + 4) / τ ^ 2 := by
      have h1' : (ksSampleSize q τ : ℝ) * Real.log (q : ℝ) ≤ (A / τ ^ 2) * (q : ℝ) :=
        mul_le_mul hs_le hlogq hlog_nn (by positivity)
      have h2' : (4 : ℝ) ≤ 4 / τ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith [show (A / τ ^ 2) * (q : ℝ) + 4 / τ ^ 2 = (A * (q : ℝ) + 4) / τ ^ 2 by ring]
    have hA4 : 8 * (A * (q : ℝ) + 4) + 1 ≤ 20 * A * (q : ℝ) := by dsimp only [A]; nlinarith
    have hstep : 8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2 ≤
        8 * (A * (q : ℝ) + 4) / τ ^ 4 := by
      calc 8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2
          ≤ 8 * ((A * (q : ℝ) + 4) / τ ^ 2) / τ ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
        _ = 8 * (A * (q : ℝ) + 4) / τ ^ 4 := by field_simp
    have h1τ4 : (1 : ℝ) ≤ 1 / τ ^ 4 := by rw [one_le_div (by positivity)]; exact hτ4_le1
    have hle2 : 8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2 + 1 ≤
        20 * A * (q : ℝ) / τ ^ 4 := by
      have hdiv : (8 * (A * (q : ℝ) + 4) + 1) / τ ^ 4 ≤ 20 * A * (q : ℝ) / τ ^ 4 :=
        div_le_div_of_nonneg_right hA4 (by positivity)
      linarith [show 8 * (A * (q : ℝ) + 4) / τ ^ 4 + 1 / τ ^ 4 =
        (8 * (A * (q : ℝ) + 4) + 1) / τ ^ 4 by ring]
    have hle1 : (1 : ℝ) ≤ 20 * A * (q : ℝ) / τ ^ 4 := by
      rw [one_le_div (by positivity)]; nlinarith
    exact max_le hle1 (hceil.le.trans hle2)
  exact ⟨hB_le, hs_le, hm_le⟩

/-- The step count of `maxTwoCSPSampleAlgo` is bounded by `n^2 + 2^(C_q / τ^2)` for fixed `q`
(`main.tex:882`). -/
theorem maxTwoCSPSteps_bound {q : ℕ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {τ : ℝ}, 0 < τ → τ ≤ 1 →
      (maxTwoCSPSteps n q τ : ℝ) ≤ (n : ℝ) ^ 2 + (2 : ℝ) ^ (C / τ ^ 2) := by
  let A : ℝ := 5000 * ((q : ℝ) + 2) ^ 2
  let C : ℝ := 100 * ((q : ℝ) + 2) * A
  refine ⟨C, by positivity, fun n τ hτ0 hτ1 => ?_⟩
  unfold maxTwoCSPSteps
  by_cases h1 : 1 ≤ τ
  · simp only [h1, ↓reduceIte, Nat.cast_one]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (C / τ ^ 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith [sq_nonneg (n : ℝ)]
  simp only [h1, ↓reduceIte]
  set B := ksNumBlocks τ
  set s := ksSampleSize q τ
  set m := ksEvalSamples q τ
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
  have hA1 : 1 ≤ A := by dsimp only [A]; nlinarith
  have hA_nn : 0 ≤ A := by linarith
  obtain ⟨hB_le, hs_le, hm_le⟩ := ks_params_le hq hτ0 hτ1
  set X : ℝ := A / τ ^ 2
  have hX_ge1 : (1 : ℝ) ≤ X := by dsimp only [X]; rw [one_le_div (by positivity)]; linarith
  have hqA : 20 * (q : ℝ) ≤ A := by dsimp only [A]; nlinarith
  have hq_le_X : (q : ℝ) ≤ X := by dsimp only [X]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hB_le_X : (B : ℝ) ≤ X :=
    hB_le.trans (div_le_div_of_nonneg_right (by dsimp only [A]; nlinarith) (by positivity))
  have hm_le_X3 : (m : ℝ) ≤ X ^ 3 := by
    refine hm_le.trans ?_
    have h1' : 20 * A * (q : ℝ) ≤ A ^ 3 := by
      have hA20 : 20 * (q : ℝ) ≤ A ^ 2 := by nlinarith
      nlinarith
    have h2' : X ^ 3 = A ^ 3 / τ ^ 6 := by dsimp only [X]; ring
    rw [h2']
    have hdiv : 20 * A * (q : ℝ) / τ ^ 4 ≤ 20 * A * (q : ℝ) / τ ^ 6 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : τ ^ 6 = τ ^ 4 * τ ^ 2 := by ring
      have hfac : 0 ≤ 20 * A * (q : ℝ) * τ ^ 4 := by positivity
      calc 20 * A * (q : ℝ) * τ ^ 6 = (20 * A * (q : ℝ) * τ ^ 4) * τ ^ 2 := by rw [h6]; ring
        _ ≤ (20 * A * (q : ℝ) * τ ^ 4) * 1 := mul_le_mul_of_nonneg_left hτ2_le1 hfac
        _ = 20 * A * (q : ℝ) * τ ^ 4 := mul_one _
    exact hdiv.trans (div_le_div_of_nonneg_right h1' (by positivity))
  have hBs_le : (B : ℝ) * (s : ℝ) + (s : ℝ) ≤ 2 * X ^ 2 := by
    have h1' : (B : ℝ) * (s : ℝ) ≤ X * X :=
      mul_le_mul hB_le_X hs_le (Nat.cast_nonneg _) (by positivity)
    have h2' : (s : ℝ) ≤ X * X := hs_le.trans (le_mul_of_one_le_left (by positivity) hX_ge1)
    linarith [show X * X = X ^ 2 by ring]
  have hqBs : (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ)) ≤ 2 * X ^ 3 := by
    have := mul_le_mul hq_le_X hBs_le (by positivity) (by positivity)
    linarith [show X * (2 * X ^ 2) = 2 * X ^ 3 by ring]
  have hpoly1 : ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ)) ≤
      6 * X ^ 6 := by
    have h3 : (B : ℝ) * (s : ℝ) + 2 * (m : ℝ) ≤ 3 * X ^ 3 := by
      have h1' : (B : ℝ) * (s : ℝ) ≤ X ^ 2 := by
        have := mul_le_mul hB_le_X hs_le (Nat.cast_nonneg _) (by positivity)
        linarith [show X * X = X ^ 2 by ring]
      have hX23 : X ^ 2 ≤ X ^ 3 := by
        have := le_mul_of_one_le_right (sq_nonneg X) hX_ge1
        linarith [show X ^ 2 * X = X ^ 3 by ring]
      linarith
    have hmul := mul_le_mul h3 hqBs (by positivity) (by positivity)
    linarith [show ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ)) =
      ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) by ring,
      show 3 * X ^ 3 * (2 * X ^ 3) = 6 * X ^ 6 by ring]
  have hpoly2 : ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 ≤ 4 * X ^ 6 := by
    have hsq := mul_self_le_mul_self (by positivity) hqBs
    linarith [show ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 =
      ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) * ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) by ring,
      show (2 * X ^ 3) * (2 * X ^ 3) = 4 * X ^ 6 by ring]
  have hAMGM : (n : ℝ) * (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ)) ≤
      (n : ℝ) ^ 2 + ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 := by
    have hsq := sq_nonneg ((n : ℝ) - (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ)))
    have hexp : ((n : ℝ) - (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 =
        (n : ℝ) ^ 2 - 2 * ((n : ℝ) * (q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) +
          ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 := by ring
    linarith [sq_nonneg (n : ℝ), sq_nonneg ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ)))]
  have hqs_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ s := one_le_pow₀ hqR
  have htot : (q : ℝ) ^ s * ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) *
      ((B : ℝ) * (s : ℝ) + (s : ℝ)) + ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ (C / τ ^ 2) := by
    have h1' : (q : ℝ) ^ s * ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) *
        ((B : ℝ) * (s : ℝ) + (s : ℝ)) ≤ (q : ℝ) ^ s * (6 * X ^ 6) := by
      rw [show (q : ℝ) ^ s * ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) *
          ((B : ℝ) * (s : ℝ) + (s : ℝ)) =
        (q : ℝ) ^ s * (((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) *
          ((B : ℝ) * (s : ℝ) + (s : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left hpoly1 (by positivity)
    have h2' : ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 ≤ (q : ℝ) ^ s * (4 * X ^ 6) := by
      have := mul_le_mul_of_nonneg_right hqs_ge1 (show (0 : ℝ) ≤ 4 * X ^ 6 by positivity)
      linarith
    have hsum10 : (q : ℝ) ^ s * ((B : ℝ) * (s : ℝ) + 2 * (m : ℝ)) * (q : ℝ) *
        ((B : ℝ) * (s : ℝ) + (s : ℝ)) + ((q : ℝ) * ((B : ℝ) * (s : ℝ) + (s : ℝ))) ^ 2 ≤
        (q : ℝ) ^ s * (10 * X ^ 6) := by linarith
    have hC_bd : (2 * (q : ℝ) + 16) * X ≤ C / τ ^ 2 := by
      dsimp only [X, C]
      rw [show (2 * (q : ℝ) + 16) * (A / τ ^ 2) = ((2 * (q : ℝ) + 16) * A) / τ ^ 2 by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hA_nn) (by positivity)
    exact hsum10.trans (ks_rpow_combine hqR hX_ge1 hs_le hC_bd)
  push_cast
  linarith

/-! #### Variance & Martingale Orthogonality Helpers -/

/-- Exact sum-of-squares variance bound for `s` independent uniform samples of a `[0, 1]`-valued
function `f : α → ℝ`. -/
private theorem sum_sq_sub_mean_le {α : Type*} [Fintype α] [Nonempty α] (s : ℕ)
    (f : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    let μ : ℝ := (∑ a : α, f a) / (Fintype.card α : ℝ)
    ∑ ω : Fin s → α, ((∑ j : Fin s, f (ω j)) - (s : ℝ) * μ) ^ 2 ≤
      (Fintype.card α : ℝ) ^ s * ((s : ℝ) * μ) := by
  intro μ
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmean0 : ∑ a : α, (f a - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [μ]
    field_simp
    ring
  have hrew : ∀ ω : Fin s → α,
      ((∑ j : Fin s, f (ω j)) - (s : ℝ) * μ) ^ 2 =
        ∑ j₁ : Fin s, ∑ j₂ : Fin s, (f (ω j₁) - μ) * (f (ω j₂) - μ) := by
    intro ω
    have hdiff : (∑ j : Fin s, f (ω j)) - (s : ℝ) * μ = ∑ j : Fin s, (f (ω j) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hterm : ∀ j₁ : Fin s,
      ∑ ω : Fin s → α, ∑ j₂ : Fin s, (f (ω j₁) - μ) * (f (ω j₂) - μ) =
        (Fintype.card α : ℝ) ^ (s - 1) * ∑ a : α, (f a - μ) ^ 2 := by
    intro j₁
    rw [Finset.sum_comm]
    have hdiag : ∀ j₂ : Fin s,
        ∑ ω : Fin s → α, (f (ω j₁) - μ) * (f (ω j₂) - μ) =
          if j₂ = j₁ then (Fintype.card α : ℝ) ^ (s - 1) * ∑ a : α, (f a - μ) ^ 2 else 0 := by
      intro j₂
      by_cases h12 : j₂ = j₁
      · subst h12
        simp only [↓reduceIte]
        have hsplit := Fintype.sum_equiv (Equiv.piSplitAt j₂ (fun _ : Fin s => α))
          (fun ω => (f (ω j₂) - μ) * (f (ω j₂) - μ))
          (fun p => (f p.1 - μ) ^ 2)
          (fun ω => by simp [Equiv.piSplitAt, sq])
        rw [hsplit, Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_pi, Fintype.card_unique, Finset.prod_const, Fintype.card_subtype_compl,
          Fintype.card_fin, Nat.cast_pow]
        rw [← Finset.mul_sum]
      · simp only [h12, ↓reduceIte]
        have hsplit := Fintype.sum_equiv (Equiv.piSplitAt j₂ (fun _ : Fin s => α))
          (fun ω => (f (ω j₁) - μ) * (f (ω j₂) - μ))
          (fun p => (f (p.2 ⟨j₁, Ne.symm h12⟩) - μ) * (f p.1 - μ))
          (fun ω => by simp [Equiv.piSplitAt])
        rw [hsplit, Fintype.sum_prod_type_right]
        simp only [← Finset.mul_sum, hmean0, mul_zero, Finset.sum_const_zero]
    simp only [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hvar : ∑ a : α, (f a - μ) ^ 2 ≤ (Fintype.card α : ℝ) * μ := by
      have hexp : ∑ a : α, (f a - μ) ^ 2 = (∑ a : α, f a ^ 2) - (Fintype.card α : ℝ) * μ ^ 2 := by
        have h1 : ∑ a : α, (f a - μ) ^ 2 =
            (∑ a : α, f a ^ 2) - 2 * μ * (∑ a : α, f a) + (Fintype.card α : ℝ) * μ ^ 2 := by
          have : ∀ a : α, (f a - μ) ^ 2 = f a ^ 2 - 2 * μ * f a + μ ^ 2 := fun a => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h2 : ∑ a : α, f a = (Fintype.card α : ℝ) * μ := by dsimp only [μ]; field_simp
        rw [h1, h2]; ring
      have hsq_le : ∑ a : α, f a ^ 2 ≤ ∑ a : α, f a :=
        Finset.sum_le_sum fun a _ => by nlinarith [hf0 a, hf1 a]
      have h2 : ∑ a : α, f a = (Fintype.card α : ℝ) * μ := by dsimp only [μ]; field_simp
      nlinarith [sq_nonneg μ]
    have hpow : (Fintype.card α : ℝ) ^ (s - 1) * (Fintype.card α : ℝ) =
        (Fintype.card α : ℝ) ^ s := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    calc (s : ℝ) * ((Fintype.card α : ℝ) ^ (s - 1) * ∑ a : α, (f a - μ) ^ 2)
        ≤ (s : ℝ) * ((Fintype.card α : ℝ) ^ (s - 1) * ((Fintype.card α : ℝ) * μ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar (by positivity)) (by positivity)
      _ = ((Fintype.card α : ℝ) ^ (s - 1) * (Fintype.card α : ℝ)) * ((s : ℝ) * μ) := by ring
      _ = (Fintype.card α : ℝ) ^ s * ((s : ℝ) * μ) := by rw [hpow]

/-- Cauchy–Schwarz over a finite index set: `(∑ i, |g i|)^2 ≤ |ι| * ∑ i, (g i)^2`. -/
private theorem sum_abs_sq_le {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i : ι, |g i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (|g i| - |g j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (|g i| - |g j|) ^ 2 =
      2 * ((Fintype.card ι : ℝ) * (∑ i : ι, g i ^ 2) - (∑ i : ι, |g i|) ^ 2) := by
    have hpt : ∀ i j : ι, (|g i| - |g j|) ^ 2 = g i ^ 2 - 2 * (|g i| * |g j|) + g j ^ 2 := by
      intro i j; rw [sub_sq, sq_abs, sq_abs]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    ring
  linarith

/-- `ksPastLabels b` depends only on `S c` for `c.val < b`. -/
private theorem ksPastLabels_congr {n q B s : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) {S₁ S₂ : Fin B → Fin s → Fin n} :
    ∀ (b : ℕ), (∀ c : Fin B, c.val < b → S₁ c = S₂ c) →
      ∀ (c : Fin B) (hc : c.val < b) (j : Fin s),
        ksPastLabels hq I R y S₁ b c hc j = ksPastLabels hq I R y S₂ b c hc j
  | 0, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | b + 1, hS, c, hc, j => by
    simp only [ksPastLabels]
    split_ifs with hlt
    · exact ksPastLabels_congr hq I R y b (fun c' hc' => hS c' (by omega)) c hlt j
    · have hc_eq : c.val = b := by omega
      have hSc : S₁ c = S₂ c := hS c hc
      rw [hSc]
      unfold ksGreedyLabel
      congr 1
      ext a
      unfold ksVertexScore
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      split_ifs with hc'
      · have hSc' : S₁ c' = S₂ c' := hS c' (by omega)
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [hSc', ksPastLabels_congr hq I R y b (fun d hd => hS d (by omega)) c' hc' j']
      · rfl

/-- `ksGreedyLabel b` (and hence `ksCandidateAssign` on block `b`) depends only on `S c` for
`c.val < b`. -/
private theorem ksGreedyLabel_congr {n q B s : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) {S₁ S₂ : Fin B → Fin s → Fin n}
    {b : ℕ} (hS : ∀ c : Fin B, c.val < b → S₁ c = S₂ c) (v : Fin n) :
    ksGreedyLabel hq I R y S₁ b (ksPastLabels hq I R y S₁ b) v =
      ksGreedyLabel hq I R y S₂ b (ksPastLabels hq I R y S₂ b) v := by
  unfold ksGreedyLabel
  congr 1; ext a
  unfold ksVertexScore
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS c hc, ksPastLabels_congr hq I R y b hS c hc j]
  · rfl

/-- On any block `c` with `c.val < b` and any sample `S c j` landing in block `c`,
`ksPastLabels b c hc j` equals `ksCandidateAssign (S c j)`. -/
private theorem ksPastLabels_eq_candidate {n q B s : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (y : Fin s → Fin q) (S : Fin B → Fin s → Fin n) :
    ∀ (b : ℕ) (c : Fin B) (hc : c.val < b) (j : Fin s),
      (S c j).val % B = c.val →
      ksPastLabels hq I R y S b c hc j = ksCandidateAssign hq I R y S (S c j)
  | 0, _, hc, _, _ => absurd hc (Nat.not_lt_zero _)
  | b + 1, c, hc, j, hmod => by
    simp only [ksPastLabels]
    split_ifs with hlt
    · exact ksPastLabels_eq_candidate hq I R y S b c hlt j hmod
    · have hcb : c.val = b := by omega
      unfold ksCandidateAssign
      rw [hmod, hcb]

/-- Martingale orthogonality for past-block estimation errors (`Z_c` for `c < k`):
`∑_S (∑_{c < k} Z_c(S))^2 ≤ |Ω_S| * (n / s) * ∑_{c < k} |V_c|`. -/
private theorem martingale_past_error_sq_sum {n q B s : ℕ} (hn : 0 < n) (hq : 0 < q) (hs : 0 < s)
    (I : MaxTwoCSP n q) (R : Fin s → Fin n) (y : Fin s → Fin q) (v : Fin n) (a : Fin q) :
    ∀ k : ℕ, k ≤ B →
      let x := fun S => ksCandidateAssign hq I R y S
      let Z : Fin B → (Fin B → Fin s → Fin n) → ℝ := fun c S =>
        ((n : ℝ) / (s : ℝ)) *
            (∑ j : Fin s,
              if (S c j).val % B = c.val ∧ I.P v (S c j) a (x S (S c j)) then (1 : ℝ) else 0) -
          ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B = c.val),
            if I.P v u a (x S u) then (1 : ℝ) else 0
      ∑ S : Fin B → Fin s → Fin n,
          (∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k), Z c S) ^ 2 ≤
        (Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / (s : ℝ)) *
          ∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k),
            ((Finset.univ.filter fun u : Fin n => u.val % B = c.val).card : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    intro x Z
    have hkB : k < B := by omega
    let ck : Fin B := ⟨k, hkB⟩
    have hfilt : (Finset.univ.filter fun c : Fin B => c.val < k + 1) =
        insert ck (Finset.univ.filter fun c : Fin B => c.val < k) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, ck]; omega
    have hck_not : ck ∉ Finset.univ.filter (fun c : Fin B => c.val < k) := by
      simp [ck]
    have hsplit_sum : ∀ S,
        (∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k + 1), Z c S) ^ 2 =
          (∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k), Z c S) ^ 2 +
          2 * (∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k), Z c S) * Z ck S +
          Z ck S ^ 2 := by
      intro S
      rw [hfilt, Finset.sum_insert hck_not]; ring
    simp_rw [hsplit_sum, Finset.sum_add_distrib]
    -- Show `x S u` for `u.val % B = c.val` (`c.val ≤ k`) is independent of `S ck`.
    have hx_indep : ∀ (S₁ S₂ : Fin B → Fin s → Fin n),
        (∀ c : Fin B, c ≠ ck → S₁ c = S₂ c) →
        ∀ u : Fin n, u.val % B ≤ k → x S₁ u = x S₂ u := by
      intro S₁ S₂ hS u hu
      exact ksGreedyLabel_congr hq I R y (fun c hc => hS c (by
        intro heq; rw [heq] at hc; dsimp only [ck] at hc; omega)) u
    have hZ_prev_indep : ∀ (S₁ S₂ : Fin B → Fin s → Fin n),
        (∀ c : Fin B, c ≠ ck → S₁ c = S₂ c) →
        ∀ c : Fin B, c.val < k → Z c S₁ = Z c S₂ := by
      intro S₁ S₂ hS c hc
      have hne : c ≠ ck := fun h => by rw [h] at hc; dsimp only [ck] at hc; omega
      dsimp only [Z]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hS c hne]
        by_cases hm : (S₂ c j).val % B = c.val
        · rw [hx_indep S₁ S₂ hS (S₂ c j) (by omega)]
        · simp [hm]
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hm : u.val % B = c.val := (Finset.mem_filter.mp hu).2
        rw [hx_indep S₁ S₂ hS u (by omega)]
    -- Split `S` via `Equiv.piSplitAt ck`.
    let e := Equiv.piSplitAt ck (fun _ : Fin B => Fin s → Fin n)
    have hcross_zero :
        ∑ S : Fin B → Fin s → Fin n,
          2 * (∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k), Z c S) * Z ck S = 0 := by
      rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun S_rest _ => ?_
      let S₀ := e.symm (fun _ => ⟨0, hn⟩, S_rest)
      have hagree : ∀ (Sc : Fin s → Fin n) (c : Fin B), c ≠ ck → e.symm (Sc, S_rest) c = S₀ c := by
        intro Sc c hne
        simp only [e, S₀, Equiv.piSplitAt_symm_apply, hne, ↓reduceDIte]
      have hprev_eq : ∀ Sc : Fin s → Fin n,
          (∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k), Z c (e.symm (Sc, S_rest))) =
            ∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < k), Z c S₀ := fun Sc =>
        Finset.sum_congr rfl fun c hc => hZ_prev_indep _ _ (hagree Sc) c (Finset.mem_filter.mp hc).2
      simp_rw [hprev_eq, ← Finset.mul_sum]
      suffices hzero : ∑ Sc : Fin s → Fin n, Z ck (e.symm (Sc, S_rest)) = 0 by
        rw [hzero, mul_zero]
      -- Compute `∑ Sc, Z ck (e.symm (Sc, S_rest)) = 0`.
      let f : Fin n → ℝ := fun u =>
        if u.val % B = k ∧ I.P v u a (x S₀ u) then 1 else 0
      have hZck : ∀ Sc : Fin s → Fin n,
          Z ck (e.symm (Sc, S_rest)) =
            ((n : ℝ) / (s : ℝ)) * (∑ j : Fin s, f (Sc j)) - ∑ u : Fin n, f u := by
        intro Sc
        dsimp only [Z, f, ck]
        have hSc : e.symm (Sc, S_rest) ck = Sc := by simp [e]
        rw [hSc]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hm : (Sc j).val % B = k
          · rw [hx_indep (e.symm (Sc, S_rest)) S₀ (hagree Sc) (Sc j) (by omega)]
          · simp [hm]
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hm : u.val % B = k
          · simp only [hm, true_and, ↓reduceIte]
            rw [hx_indep (e.symm (Sc, S_rest)) S₀ (hagree Sc) u (by omega)]
          · simp [hm]
      simp_rw [hZck, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      have hsum_f : ∑ Sc : Fin s → Fin n, ∑ j : Fin s, f (Sc j) =
          (s : ℝ) * ((n : ℝ) ^ (s - 1)) * ∑ u : Fin n, f u := by
        rw [Finset.sum_comm]
        have hj : ∀ j : Fin s, ∑ Sc : Fin s → Fin n, f (Sc j) =
            (n : ℝ) ^ (s - 1) * ∑ u : Fin n, f u := by
          intro j
          rw [Fintype.sum_equiv (Equiv.piSplitAt j (fun _ : Fin s => Fin n))
            (fun Sc => f (Sc j)) (fun p => f p.1) (fun _ => rfl), Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_pi, Fintype.card_unique, Finset.prod_const, Fintype.card_subtype_compl,
            Fintype.card_fin, Nat.cast_pow]
          rw [← Finset.mul_sum]
        simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_f]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (n : ℝ) * (n : ℝ) ^ (s - 1) = (n : ℝ) ^ s := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs]
      push_cast
      calc (n : ℝ) / (s : ℝ) * ((s : ℝ) * (n : ℝ) ^ (s - 1) * ∑ u : Fin n, f u) -
            (n : ℝ) ^ s * ∑ u : Fin n, f u
          = ((n : ℝ) * (n : ℝ) ^ (s - 1)) * ∑ u : Fin n, f u -
            (n : ℝ) ^ s * ∑ u : Fin n, f u := by field_simp
        _ = 0 := by rw [hpow, sub_self]
    -- Bound `∑ S, Z ck S ^ 2` via `sum_sq_sub_mean_le`.
    have hsq_ck : ∑ S : Fin B → Fin s → Fin n, Z ck S ^ 2 ≤
        (Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / (s : ℝ)) *
          ((Finset.univ.filter fun u : Fin n => u.val % B = k).card : ℝ) := by
      rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      have hper : ∀ S_rest : ∀ c : {c : Fin B // c ≠ ck}, Fin s → Fin n,
          ∑ Sc : Fin s → Fin n, Z ck (e.symm (Sc, S_rest)) ^ 2 ≤
            (n : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) *
              ((Finset.univ.filter fun u : Fin n => u.val % B = k).card : ℝ) := by
        intro S_rest
        let S₀ := e.symm (fun _ => ⟨0, hn⟩, S_rest)
        have hagree : ∀ (Sc : Fin s → Fin n) (c : Fin B),
            c ≠ ck → e.symm (Sc, S_rest) c = S₀ c := fun Sc c hne => by
          simp only [e, S₀, Equiv.piSplitAt_symm_apply, hne, ↓reduceDIte]
        let f : Fin n → ℝ := fun u =>
          if u.val % B = k ∧ I.P v u a (x S₀ u) then 1 else 0
        have hZck : ∀ Sc : Fin s → Fin n,
            Z ck (e.symm (Sc, S_rest)) =
              ((n : ℝ) / (s : ℝ)) *
                ((∑ j : Fin s, f (Sc j)) - (s : ℝ) * ((∑ u : Fin n, f u) / (n : ℝ))) := by
          intro Sc
          have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp only [Z, ck]
          have hSc : e.symm (Sc, S_rest) ck = Sc := by simp [e]
          rw [hSc]
          have h1 : (∑ j : Fin s, if (Sc j).val % B = k ∧
              I.P v (Sc j) a (x (e.symm (Sc, S_rest)) (Sc j)) then (1 : ℝ) else 0) =
              ∑ j : Fin s, f (Sc j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [f]
            by_cases hm : (Sc j).val % B = k
            · rw [hx_indep (e.symm (Sc, S_rest)) S₀ (hagree Sc) (Sc j) (by omega)]
            · simp [hm]
          have h2 : (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B = k),
              if I.P v u a (x (e.symm (Sc, S_rest)) u) then (1 : ℝ) else 0) =
              ∑ u : Fin n, f u := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [f]
            by_cases hm : u.val % B = k
            · simp only [hm, true_and, ↓reduceIte]
              rw [hx_indep (e.symm (Sc, S_rest)) S₀ (hagree Sc) u (by omega)]
            · simp [hm]
          rw [h1, h2]
          field_simp
        simp_rw [hZck, mul_pow, ← Finset.mul_sum]
        have hvar := sum_sq_sub_mean_le s f
          (fun u => by dsimp only [f]; split_ifs <;> norm_num)
          (fun u => by dsimp only [f]; split_ifs <;> norm_num)
        simp only [Fintype.card_fin] at hvar
        have hsum_le : ∑ u : Fin n, f u ≤
            ((Finset.univ.filter fun u : Fin n => u.val % B = k).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hm : u.val % B = k
          · simp only [f, hm, true_and, ↓reduceIte, Nat.cast_one]; split_ifs <;> norm_num
          · simp only [f, hm, false_and, ↓reduceIte, Nat.cast_zero, le_refl]
        have hmul := mul_le_mul_of_nonneg_left hvar (sq_nonneg ((n : ℝ) / (s : ℝ)))
        have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsimp : ((n : ℝ) / (s : ℝ)) ^ 2 *
            ((n : ℝ) ^ s * ((s : ℝ) * ((∑ u : Fin n, f u) / (n : ℝ)))) =
            (n : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) * (∑ u : Fin n, f u) := by
          field_simp
        rw [hsimp] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      calc ∑ S_rest : ∀ c : {c : Fin B // c ≠ ck}, Fin s → Fin n,
            ∑ Sc : Fin s → Fin n, Z ck (e.symm (Sc, S_rest)) ^ 2
          ≤ ∑ _S_rest : ∀ c : {c : Fin B // c ≠ ck}, Fin s → Fin n,
              (n : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) *
                ((Finset.univ.filter fun u : Fin n => u.val % B = k).card : ℝ) :=
            Finset.sum_le_sum fun S_rest _ => hper S_rest
        _ = (Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / (s : ℝ)) *
              ((Finset.univ.filter fun u : Fin n => u.val % B = k).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hcard_eq : (Fintype.card (∀ c : {c : Fin B // c ≠ ck}, Fin s → Fin n) : ℝ) *
                (n : ℝ) ^ s = (Fintype.card (Fin B → Fin s → Fin n) : ℝ) := by
              have h1 := Fintype.card_congr e
              rw [Fintype.card_prod] at h1
              have hfn : Fintype.card (Fin s → Fin n) = n ^ s := by simp
              rw [hfn] at h1
              have h1R : (Fintype.card (Fin B → Fin s → Fin n) : ℝ) =
                  (n : ℝ) ^ s *
                    (Fintype.card (∀ c : {c : Fin B // c ≠ ck}, Fin s → Fin n) : ℝ) := by
                exact_mod_cast h1
              linarith
            calc _ = ((Fintype.card (∀ c : {c : Fin B // c ≠ ck}, Fin s → Fin n) : ℝ) *
                      (n : ℝ) ^ s) * ((n : ℝ) / (s : ℝ)) *
                      ((Finset.univ.filter fun u : Fin n => u.val % B = k).card : ℝ) := by ring
              _ = _ := by rw [hcard_eq]
    rw [hcross_zero, add_zero, hfilt, Finset.sum_insert hck_not, mul_add, add_comm]
    exact add_le_add hsq_ck (ih (by omega))

/-- Expected loss of the true-seed greedy assignment `x^{(y_true)}` over uniform `(R, S)`. -/
theorem expected_true_guess_loss_le {n q B s : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hB : 0 < B) (hs : 0 < s) (I : MaxTwoCSP n q) (xstar : Fin n → Fin q) :
    let yTrue : (Fin s → Fin n) → (Fin s → Fin q) := fun R j => xstar (R j)
    let xTrue : (Fin s → Fin n) → (Fin B → Fin s → Fin n) → (Fin n → Fin q) :=
      fun R S => ksCandidateAssign hq I R (yTrue R) S
    ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n,
        ((I.satVal xstar : ℝ) - (I.satVal (xTrue R S) : ℝ)) ≤
      (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
        ((4 * (q : ℝ) / Real.sqrt (s : ℝ) + 1 / (2 * (B : ℝ))) * (n : ℝ) ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro yTrue xTrue
  -- Step 1: deterministic hybrid telescoping for any `(R, S)`.
  let errPast : (Fin s → Fin n) → (Fin B → Fin s → Fin n) → Fin n → Fin q → ℝ :=
    fun R S v a =>
      ((n : ℝ) / (s : ℝ)) *
        (∑ c : Fin B, if c.val < v.val % B then
          ∑ j : Fin s, if (S c j).val % B = c.val ∧ I.P v (S c j) a (xTrue R S (S c j))
            then (1 : ℝ) else 0 else 0) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B < v.val % B),
          if I.P v u a (xTrue R S u) then (1 : ℝ) else 0
  let errFut : (Fin s → Fin n) → Fin n → Fin q → ℝ :=
    fun R v a =>
      ((n : ℝ) / (s : ℝ)) *
        (∑ j : Fin s, if v.val % B < (R j).val % B ∧ I.P v (R j) a (xstar (R j))
          then (1 : ℝ) else 0) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin n => v.val % B < u.val % B),
          if I.P v u a (xstar u) then (1 : ℝ) else 0
  -- Intra-block ordered distinct pairs count ≤ `n^2 / B`.
  have hintra : ∑ b : Fin B,
      ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card *
        ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card - 1) : ℝ) ≤
      (n : ℝ) ^ 2 / (B : ℝ) := by
    have hcard_le : ∀ b : Fin B,
        (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card ≤ n / B + 1 := by
      intro b
      have hsub : (Finset.univ.filter fun u : Fin n => u.val % B = b.val) ⊆
          (Finset.range (n / B + 1)).attach.image fun k =>
            if h : k.1 * B + b.val < n then ⟨k.1 * B + b.val, h⟩ else ⟨0, hn⟩ := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [Finset.mem_image]
        have hlt : u.val / B < n / B + 1 := by
          have : u.val / B ≤ n / B := Nat.div_le_div_right u.isLt.le
          omega
        refine ⟨⟨u.val / B, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, ?_⟩
        have hdiv : u.val / B * B + b.val = u.val := by
          rw [← hu, Nat.mul_comm]; exact Nat.div_add_mod u.val B
        have hlt_n : u.val / B * B + b.val < n := by rw [hdiv]; exact u.isLt
        simp only [hlt_n, ↓reduceDIte]
        exact Fin.ext hdiv
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hsum_vb : ∑ b : Fin B,
        (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card = n := by
      rw [← Finset.card_biUnion]
      · have hu : Finset.univ.biUnion (fun b : Fin B =>
            Finset.univ.filter fun u : Fin n => u.val % B = b.val) = Finset.univ := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact iff_true_intro ⟨⟨u.val % B, Nat.mod_lt _ hB⟩, rfl⟩
        rw [hu, Finset.card_univ, Fintype.card_fin]
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
    have hnat : ∑ b : Fin B,
        (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card *
          ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card - 1) ≤
        n * (n / B) := by
      calc _ ≤ ∑ b : Fin B,
            (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card * (n / B) :=
            Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ (Nat.sub_le_of_le_add (hcard_le b))
        _ = (∑ b : Fin B, (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card) *
            (n / B) := (Finset.sum_mul _ _ _).symm
        _ = n * (n / B) := by rw [hsum_vb]
    have hR : (∑ b : Fin B,
        ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card *
          ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card - 1) : ℝ)) ≤
        (n : ℝ) * ((n / B : ℕ) : ℝ) := by
      have hcast : ((∑ b : Fin B,
          (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card *
            ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card - 1) : ℕ) : ℝ) ≤
          ((n * (n / B) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      convert hcast using 1
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h0 : (Finset.univ.filter fun u : Fin n => u.val % B = b.val).card = 0
      · simp [h0]
      · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; push_cast; ring
    have hdiv : ((n / B : ℕ) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hB)]
      exact_mod_cast Nat.div_mul_le_self n B
    exact hR.trans (by
      calc (n : ℝ) * ((n / B : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (n : ℝ) ^ 2 / (B : ℝ) := by ring)
  -- Pointwise hybrid telescoping bound for each `(R, S)`.
  have hpointwise : ∀ R S,
      (I.satVal xstar : ℝ) - (I.satVal (xTrue R S) : ℝ) ≤
        2 * (∑ v : Fin n, ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|)) +
          (n : ℝ) ^ 2 / (2 * (B : ℝ)) := by
    intro R S
    let x := xTrue R S
    -- Hybrid `H b`: `x` on blocks `< b`, `xstar` on blocks `≥ b`.
    let H : ℕ → Fin n → Fin q := fun b u => if u.val % B < b then x u else xstar u
    have hH0 : H 0 = xstar := by ext u; simp [H]
    have hHB : H B = x := by ext u; simp [H, Nat.mod_lt u.val hB]
    have hstep : ∀ b : Fin B,
        (I.orderedSatVal (H b.val) : ℝ) - (I.orderedSatVal (H (b.val + 1)) : ℝ) ≤
          2 * (∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val % B = b.val),
            2 * ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|)) +
          ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card *
            ((Finset.univ.filter fun u : Fin n => u.val % B = b.val).card - 1) : ℝ) := by
      intro b
      let Vb := Finset.univ.filter fun u : Fin n => u.val % B = b.val
      -- Split ordered pairs `(u, v)` (`u ≠ v`) into: neither in `Vb`, `u ∈ Vb, v ∉ Vb`,
      -- `u ∉ Vb, v ∈ Vb`, and both in `Vb`.
      let scoreG : Fin n → Fin q → ℝ := fun v a =>
        (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B < b.val),
            if I.P v u a (x u) then (1 : ℝ) else 0) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin n => b.val < u.val % B),
            if I.P v u a (xstar u) then (1 : ℝ) else 0)
      have hdiff_ord :
          (I.orderedSatVal (H b.val) : ℝ) - (I.orderedSatVal (H (b.val + 1)) : ℝ) ≤
            2 * (∑ v ∈ Vb, (scoreG v (xstar v) - scoreG v (x v))) +
              ((Vb.card : ℝ) * ((Vb.card : ℝ) - 1)) := by
        -- Expand `orderedSatVal` as sum over `u, v ∈ univ` with `u ≠ v`.
        have hord_eq : ∀ z : Fin n → Fin q,
            (I.orderedSatVal z : ℝ) =
              ∑ p : Fin n × Fin n, if p.1 ≠ p.2 ∧ I.P p.1 p.2 (z p.1) (z p.2) then 1 else 0 := by
          intro z
          rw [MaxTwoCSP.orderedSatVal, Fintype.sum_prod_type]
          push_cast
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.erase u).filter (fun v : Fin n => I.P u v (z u) (z v) = true) =
              Finset.univ.filter (fun v : Fin n => u ≠ v ∧ I.P u v (z u) (z v) = true) := by
            ext v; simp [ne_comm]
          rw [hfilt, Finset.sum_filter]
        rw [hord_eq (H b.val), hord_eq (H (b.val + 1)), ← Finset.sum_sub_distrib]
        -- Partition `Fin n × Fin n` into 4 cases based on membership in `Vb`.
        let g : Fin n × Fin n → ℝ := fun p =>
          (if p.1 ≠ p.2 ∧ I.P p.1 p.2 (H b.val p.1) (H b.val p.2) then (1 : ℝ) else 0) -
          (if p.1 ≠ p.2 ∧ I.P p.1 p.2 (H (b.val + 1) p.1) (H (b.val + 1) p.2) then 1 else 0)
        have hg_bound : ∀ p : Fin n × Fin n,
            g p ≤ (if p.1 ∈ Vb ∧ p.2 ∉ Vb then g p else 0) +
                  (if p.1 ∉ Vb ∧ p.2 ∈ Vb then g p else 0) +
                  (if p.1 ∈ Vb ∧ p.2 ∈ Vb ∧ p.1 ≠ p.2 then 1 else 0) := by
          intro ⟨u, v⟩
          by_cases hu : u ∈ Vb <;> by_cases hv : v ∈ Vb
          · by_cases huv : u = v
            · subst huv; simp [g]
            · simp only [hu, hv, huv, not_true_eq_false, and_false, false_and, ↓reduceIte,
                add_zero, zero_add, ne_eq, not_false_eq_true, and_self]
              dsimp only [g]; split_ifs <;> norm_num
          · simp [hu, hv]
          · simp [hu, hv]
          · simp only [hu, hv, false_and, ↓reduceIte, add_zero]
            have hu' : H b.val u = H (b.val + 1) u := by
              have hne : u.val % B ≠ b.val := by simpa [Vb] using hu
              dsimp only [H]; split_ifs <;> first | rfl | omega
            have hv' : H b.val v = H (b.val + 1) v := by
              have hne : v.val % B ≠ b.val := by simpa [Vb] using hv
              dsimp only [H]; split_ifs <;> first | rfl | omega
            simp [g, hu', hv']
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n × Fin n)))
          fun p _ => hg_bound p
        simp_rw [Finset.sum_add_distrib] at hsum_le
        -- Evaluate the three pieces!
        have hpiece1 : ∑ p : Fin n × Fin n, (if p.1 ∈ Vb ∧ p.2 ∉ Vb then g p else 0) =
            ∑ v ∈ Vb, (scoreG v (xstar v) - scoreG v (x v)) := by
          rw [Fintype.sum_prod_type]
          have hf1 : (Finset.univ.filter fun u : Fin n => u ∈ Vb) = Vb := by ext u; simp
          have hrow : ∀ v : Fin n,
              ∑ u : Fin n, (if v ∈ Vb ∧ u ∉ Vb then g (v, u) else 0) =
                if v ∈ Vb then scoreG v (xstar v) - scoreG v (x v) else 0 := by
            intro v
            by_cases hv : v ∈ Vb
            · simp only [hv, true_and, ↓reduceIte]
              have hvmod : v.val % B = b.val := (Finset.mem_filter.mp hv).2
              have hHbv : H b.val v = xstar v := by dsimp only [H]; simp [hvmod]
              have hHb1v : H (b.val + 1) v = x v := by dsimp only [H]; simp [hvmod]
              have hsplit_u : (Finset.univ.filter fun u : Fin n => u ∉ Vb) =
                  (Finset.univ.filter fun u : Fin n => u.val % B < b.val) ∪
                  (Finset.univ.filter fun u : Fin n => b.val < u.val % B) := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  Vb]; omega
              have hdisj : Disjoint
                  (Finset.univ.filter fun u : Fin n => u.val % B < b.val)
                  (Finset.univ.filter fun u : Fin n => b.val < u.val % B) := by
                rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
              rw [← Finset.sum_filter, hsplit_u, Finset.sum_union hdisj]
              dsimp only [scoreG]
              have hlt_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B < b.val),
                  g (v, u) =
                  (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B < b.val),
                    if I.P v u (xstar v) (x u) then (1 : ℝ) else 0) -
                  (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B < b.val),
                    if I.P v u (x v) (x u) then (1 : ℝ) else 0) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun u hu => ?_
                have hum : u.val % B < b.val := (Finset.mem_filter.mp hu).2
                have hne : v ≠ u := fun h => by rw [h] at hvmod; omega
                have hHbu : H b.val u = x u := by dsimp only [H]; simp [hum]
                have hHb1u : H (b.val + 1) u = x u := by
                  dsimp only [H]; simp [show u.val % B < b.val + 1 by omega]
                simp [g, hne, hHbv, hHb1v, hHbu, hHb1u]
              have hgt_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin n => b.val < u.val % B),
                  g (v, u) =
                  (∑ u ∈ Finset.univ.filter (fun u : Fin n => b.val < u.val % B),
                    if I.P v u (xstar v) (xstar u) then (1 : ℝ) else 0) -
                  (∑ u ∈ Finset.univ.filter (fun u : Fin n => b.val < u.val % B),
                    if I.P v u (x v) (xstar u) then (1 : ℝ) else 0) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun u hu => ?_
                have hum : b.val < u.val % B := (Finset.mem_filter.mp hu).2
                have hne : v ≠ u := fun h => by rw [h] at hvmod; omega
                have hHbu : H b.val u = xstar u := by
                  dsimp only [H]; simp [show ¬ u.val % B < b.val by omega]
                have hHb1u : H (b.val + 1) u = xstar u := by
                  dsimp only [H]; simp [show ¬ u.val % B < b.val + 1 by omega]
                simp [g, hne, hHbv, hHb1v, hHbu, hHb1u]
              rw [hlt_sum, hgt_sum]; ring
            · simp [hv]
          simp_rw [hrow]
          rw [← Finset.sum_filter, hf1]
        have hpiece2 : ∑ p : Fin n × Fin n, (if p.1 ∉ Vb ∧ p.2 ∈ Vb then g p else 0) =
            ∑ p : Fin n × Fin n, (if p.1 ∈ Vb ∧ p.2 ∉ Vb then g p else 0) := by
          refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun ⟨u, v⟩ => ?_
          have hsym : g (u, v) = g (v, u) := by
            dsimp only [g]
            by_cases hne : u = v
            · subst hne; simp
            · simp [hne, Ne.symm hne, I.symm u v]
          simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, hsym, and_comm]
        have hpiece3 :
            ∑ p : Fin n × Fin n, (if p.1 ∈ Vb ∧ p.2 ∈ Vb ∧ p.1 ≠ p.2 then (1 : ℝ) else 0) =
              (Vb.card : ℝ) * ((Vb.card : ℝ) - 1) := by
          rw [Fintype.sum_prod_type]
          have hrow : ∀ u : Fin n,
              ∑ v : Fin n, (if u ∈ Vb ∧ v ∈ Vb ∧ u ≠ v then (1 : ℝ) else 0) =
                if u ∈ Vb then ((Vb.card : ℝ) - 1) else 0 := by
            intro u
            by_cases hu : u ∈ Vb
            · simp only [hu, true_and, ↓reduceIte]
              rw [← Finset.sum_filter]
              have heq : (Finset.univ.filter fun v : Fin n => v ∈ Vb ∧ u ≠ v) = Vb.erase u := by
                ext v; simp [ne_comm, and_comm]
              rw [heq, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul, mul_one,
                Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
            · simp [hu]
          simp_rw [hrow, ← Finset.sum_filter,
            show (Finset.univ.filter fun u : Fin n => u ∈ Vb) = Vb by ext u; simp,
            Finset.sum_const, nsmul_eq_mul]
        rw [hpiece2, hpiece1, hpiece3] at hsum_le
        linarith
      -- Bound `scoreG v (xstar v) - scoreG v (x v)` for every `v ∈ Vb` using greedy optimality.
      have hv_bound : ∀ v ∈ Vb,
          scoreG v (xstar v) - scoreG v (x v) ≤
            2 * ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|) := by
        intro v hv
        have hvmod : v.val % B = b.val := (Finset.mem_filter.mp hv).2
        have hgreed : ksVertexScore I R (yTrue R) S b.val
            (ksPastLabels hq I R (yTrue R) S b.val) v (xstar v) ≤
            ksVertexScore I R (yTrue R) S b.val
              (ksPastLabels hq I R (yTrue R) S b.val) v (x v) := by
          have hxv : x v = ksGreedyLabel hq I R (yTrue R) S b.val
              (ksPastLabels hq I R (yTrue R) S b.val) v := by
            dsimp only [x, xTrue, ksCandidateAssign]; rw [hvmod]
          rw [hxv]
          exact score_le_argmaxFin hq _ (xstar v)
        have hsc_eq : ∀ a : Fin q,
            ((n : ℝ) / (s : ℝ)) *
              (ksVertexScore I R (yTrue R) S b.val
                (ksPastLabels hq I R (yTrue R) S b.val) v a : ℝ) =
              scoreG v a + errPast R S v a + errFut R v a := by
          intro a
          have h1 : (ksVertexScore I R (yTrue R) S b.val
              (ksPastLabels hq I R (yTrue R) S b.val) v a : ℝ) =
              (∑ c : Fin B, if c.val < b.val then
                ∑ j : Fin s, if (S c j).val % B = c.val ∧ I.P v (S c j) a (xTrue R S (S c j))
                  then (1 : ℝ) else 0 else 0) +
              (∑ j : Fin s, if b.val < (R j).val % B ∧ I.P v (R j) a (xstar (R j))
                then (1 : ℝ) else 0) := by
            unfold ksVertexScore
            push_cast
            congr 1
            · refine Finset.sum_congr rfl fun c _ => ?_
              split_ifs with hc
              · push_cast
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hm : (S c j).val % B = c.val
                · rw [ksPastLabels_eq_candidate hq I R (yTrue R) S b.val c hc j hm]
                · simp [hm]
              · exact Nat.cast_zero
          rw [h1]
          dsimp only [scoreG, errPast, errFut]
          rw [hvmod]
          ring
        have hgreedR : scoreG v (xstar v) + errPast R S v (xstar v) + errFut R v (xstar v) ≤
            scoreG v (x v) + errPast R S v (x v) + errFut R v (x v) := by
          rw [← hsc_eq (xstar v), ← hsc_eq (x v)]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgreed) (by positivity)
        have hle1 : |errPast R S v (xstar v)| + |errFut R v (xstar v)| ≤
            ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|) :=
          Finset.single_le_sum (f := fun a : Fin q => |errPast R S v a| + |errFut R v a|)
            (fun _ _ => by positivity) (Finset.mem_univ (xstar v))
        have hle2 : |errPast R S v (x v)| + |errFut R v (x v)| ≤
            ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|) :=
          Finset.single_le_sum (f := fun a : Fin q => |errPast R S v a| + |errFut R v a|)
            (fun _ _ => by positivity) (Finset.mem_univ (x v))
        have hab1 := le_abs_self (errPast R S v (x v))
        have hab2 := le_abs_self (errFut R v (x v))
        have hab3 := neg_le_abs (errPast R S v (xstar v))
        have hab4 := neg_le_abs (errFut R v (xstar v))
        linarith
      have hsum_v := Finset.sum_le_sum hv_bound
      linarith
    -- Telescope `b` from `0` to `B - 1`!
    have htelesc : (I.orderedSatVal xstar : ℝ) - (I.orderedSatVal x : ℝ) =
        ∑ b : Fin B, ((I.orderedSatVal (H b.val) : ℝ) - (I.orderedSatVal (H (b.val + 1)) : ℝ)) := by
      rw [← hH0, ← hHB]
      have hfin : ∀ m : ℕ,
          ∑ i ∈ Finset.range m, ((I.orderedSatVal (H i) : ℝ) - (I.orderedSatVal (H (i + 1)) : ℝ)) =
            (I.orderedSatVal (H 0) : ℝ) - (I.orderedSatVal (H m) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
      rw [← hfin B, Fin.sum_univ_eq_sum_range (fun i =>
        (I.orderedSatVal (H i) : ℝ) - (I.orderedSatVal (H (i + 1)) : ℝ)) B]
    have hsum_all := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hstep b
    rw [← htelesc, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
    have hpart_v : ∑ b : Fin B,
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val % B = b.val),
          2 * ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|) =
        2 * ∑ v : Fin n, ∑ a : Fin q, (|errPast R S v a| + |errFut R v a|) := by
      rw [← Finset.sum_biUnion]
      · have hu : Finset.univ.biUnion (fun b : Fin B =>
            Finset.univ.filter fun v : Fin n => v.val % B = b.val) = Finset.univ := by
          ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact iff_true_intro ⟨⟨v.val % B, Nat.mod_lt _ hB⟩, rfl⟩
        rw [hu, Finset.mul_sum]
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
    rw [hpart_v] at hsum_all
    have h2s1 : (I.orderedSatVal xstar : ℝ) = 2 * (I.satVal xstar : ℝ) := by
      exact_mod_cast (I.twice_satVal_eq_orderedSatVal xstar).symm
    have h2s2 : (I.orderedSatVal x : ℝ) = 2 * (I.satVal x : ℝ) := by
      exact_mod_cast (I.twice_satVal_eq_orderedSatVal x).symm
    have hdiv2 : (n : ℝ) ^ 2 / (B : ℝ) = 2 * ((n : ℝ) ^ 2 / (2 * (B : ℝ))) := by ring
    linarith
  -- Step 2: Sum `hpointwise` over `(R, S)` and bound the two error sums!
  have hsum_pt : ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n,
      ((I.satVal xstar : ℝ) - (I.satVal (xTrue R S) : ℝ)) ≤
      2 * (∑ v : Fin n, ∑ a : Fin q,
        ((∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errPast R S v a|) +
         (∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errFut R v a|))) +
      (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
        ((n : ℝ) ^ 2 / (2 * (B : ℝ))) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s → Fin n))) fun R _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B → Fin s → Fin n))) fun S _ =>
        hpointwise R S
    have hsum_comm4 : ∀ (F : (Fin s → Fin n) → (Fin B → Fin s → Fin n) → Fin n → Fin q → ℝ),
        ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, ∑ v : Fin n, ∑ a : Fin q, F R S v a =
          ∑ v : Fin n, ∑ a : Fin q, ∑ R : Fin s → Fin n,
            ∑ S : Fin B → Fin s → Fin n, F R S v a := by
      intro F
      calc ∑ R, ∑ S, ∑ v, ∑ a, F R S v a
          = ∑ R, ∑ v, ∑ S, ∑ a, F R S v a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ R, ∑ S, ∑ a, F R S v a := Finset.sum_comm
        _ = ∑ v, ∑ R, ∑ a, ∑ S, F R S v a :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v, ∑ a, ∑ R, ∑ S, F R S v a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    simp_rw [Finset.sum_add_distrib] at h1
    rw [hsum_comm4 (fun R S v a => |errPast R S v a|),
      hsum_comm4 (fun R _ v a => |errFut R v a|)] at h1
    have hadd_va :
        (∑ v : Fin n, ∑ a : Fin q, ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n,
          |errPast R S v a|) +
        (∑ v : Fin n, ∑ a : Fin q, ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n,
          |errFut R v a|) =
        ∑ v : Fin n, ∑ a : Fin q,
          ((∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errPast R S v a|) +
           (∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errFut R v a|)) := by
      simp_rw [Finset.sum_add_distrib]
    linarith
  -- Bound `∑ R, ∑ S, |errPast R S v a| ≤ |Ω_R| * |Ω_S| * (n / √s)`.
  have hpast_bd : ∀ (v : Fin n) (a : Fin q),
      ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errPast R S v a| ≤
        (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
          ((n : ℝ) / Real.sqrt (s : ℝ)) := by
    intro v a
    have hperR : ∀ R : Fin s → Fin n,
        ∑ S : Fin B → Fin s → Fin n, |errPast R S v a| ≤
          (Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / Real.sqrt (s : ℝ)) := by
      intro R
      have hcs := sum_abs_sq_le (fun S : Fin B → Fin s → Fin n => errPast R S v a)
      have hmart := martingale_past_error_sq_sum hn hq hs I R (yTrue R) v a (v.val % B)
        (Nat.mod_lt v.val hB).le
      have herr_eq : ∀ S, errPast R S v a =
          ∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < v.val % B),
            (((n : ℝ) / (s : ℝ)) *
              (∑ j : Fin s, if (S c j).val % B = c.val ∧
                I.P v (S c j) a (ksCandidateAssign hq I R (yTrue R) S (S c j))
                  then (1 : ℝ) else 0) -
             ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val % B = c.val),
              if I.P v u a (ksCandidateAssign hq I R (yTrue R) S u) then (1 : ℝ) else 0) := by
        intro S
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
        dsimp only [errPast, xTrue]
        congr 1
        rw [← Finset.sum_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hlt; exact ⟨⟨u.val % B, Nat.mod_lt _ hB⟩, hlt, rfl⟩
          · rintro ⟨c, hc, hu⟩; omega
        · intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
      simp_rw [herr_eq] at hcs
      have hcard_le_n : ∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < v.val % B),
          ((Finset.univ.filter fun u : Fin n => u.val % B = c.val).card : ℝ) ≤ (n : ℝ) := by
        have hnat : ∑ c ∈ Finset.univ.filter (fun c : Fin B => c.val < v.val % B),
            (Finset.univ.filter fun u : Fin n => u.val % B = c.val).card ≤ n := by
          rw [← Finset.card_biUnion]
          · exact (Finset.card_le_univ _).trans (by simp)
          · intro c₁ _ c₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
        exact_mod_cast hnat
      have hsq_bd : (∑ S : Fin B → Fin s → Fin n, |errPast R S v a|) ^ 2 ≤
          ((Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / Real.sqrt (s : ℝ))) ^ 2 := by
        have h1 : ∑ S : Fin B → Fin s → Fin n, (errPast R S v a) ^ 2 ≤
            (Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) ^ 2 / (s : ℝ)) := by
          simp_rw [herr_eq]
          calc _ ≤ (Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / (s : ℝ)) * (n : ℝ) :=
                hmart.trans (mul_le_mul_of_nonneg_left hcard_le_n (by positivity))
            _ = _ := by ring
        simp_rw [← herr_eq] at hcs
        have hsq_s : (Real.sqrt (s : ℝ)) ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
        have h2 : ((Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) / Real.sqrt (s : ℝ))) ^ 2 =
            (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
              ((Fintype.card (Fin B → Fin s → Fin n) : ℝ) * ((n : ℝ) ^ 2 / (s : ℝ))) := by
          rw [mul_pow, div_pow, hsq_s]; ring
        rw [h2]
        exact hcs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      exact le_of_sq_le_sq hsq_bd (by positivity)
    exact (Finset.sum_le_sum fun R _ => hperR R).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  -- Bound `∑ R, ∑ S, |errFut R v a| ≤ |Ω_R| * |Ω_S| * (n / √s)`.
  have hfut_bd : ∀ (v : Fin n) (a : Fin q),
      ∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errFut R v a| ≤
        (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
          ((n : ℝ) / Real.sqrt (s : ℝ)) := by
    intro v a
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm (Fintype.card (Fin s → Fin n) : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    let f : Fin n → ℝ := fun u =>
      if v.val % B < u.val % B ∧ I.P v u a (xstar u) then 1 else 0
    have hcs := sum_abs_sq_le (fun R : Fin s → Fin n => errFut R v a)
    have hvar := sum_sq_sub_mean_le s f
      (fun u => by dsimp only [f]; split_ifs <;> norm_num)
      (fun u => by dsimp only [f]; split_ifs <;> norm_num)
    simp only [Fintype.card_fin] at hvar
    have herr : ∀ R : Fin s → Fin n,
        errFut R v a = ((n : ℝ) / (s : ℝ)) *
          ((∑ j : Fin s, f (R j)) - (s : ℝ) * ((∑ u : Fin n, f u) / (n : ℝ))) := by
      intro R
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [errFut, f]
      rw [Finset.sum_filter]
      have hsum_eq : (∑ u : Fin n, if v.val % B < u.val % B then
          if I.P v u a (xstar u) then (1 : ℝ) else 0 else 0) =
          ∑ u : Fin n, if v.val % B < u.val % B ∧ I.P v u a (xstar u) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> tauto
      rw [hsum_eq]; field_simp
    have hsum_f_le : ∑ u : Fin n, f u ≤ (n : ℝ) := by
      calc ∑ u : Fin n, f u ≤ ∑ _u : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => by dsimp only [f]; split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    have hsq_bd : (∑ R : Fin s → Fin n, |errFut R v a|) ^ 2 ≤
        ((Fintype.card (Fin s → Fin n) : ℝ) * ((n : ℝ) / Real.sqrt (s : ℝ))) ^ 2 := by
      have h1 : ∑ R : Fin s → Fin n, (errFut R v a) ^ 2 ≤
          (Fintype.card (Fin s → Fin n) : ℝ) * ((n : ℝ) ^ 2 / (s : ℝ)) := by
        simp_rw [herr, mul_pow, ← Finset.mul_sum]
        have hcardR : (Fintype.card (Fin s → Fin n) : ℝ) = (n : ℝ) ^ s := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        rw [hcardR]
        have hmul := mul_le_mul_of_nonneg_left hvar (sq_nonneg ((n : ℝ) / (s : ℝ)))
        have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsimp : ((n : ℝ) / (s : ℝ)) ^ 2 *
            ((n : ℝ) ^ s * ((s : ℝ) * ((∑ u : Fin n, f u) / (n : ℝ)))) =
            (n : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) * (∑ u : Fin n, f u) := by
          field_simp
        rw [hsimp] at hmul
        calc _ ≤ (n : ℝ) ^ s * ((n : ℝ) / (s : ℝ)) * (n : ℝ) :=
              hmul.trans (mul_le_mul_of_nonneg_left hsum_f_le (by positivity))
          _ = (n : ℝ) ^ s * ((n : ℝ) ^ 2 / (s : ℝ)) := by ring
      have hsq_s : (Real.sqrt (s : ℝ)) ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
      have h2 : ((Fintype.card (Fin s → Fin n) : ℝ) * ((n : ℝ) / Real.sqrt (s : ℝ))) ^ 2 =
          (Fintype.card (Fin s → Fin n) : ℝ) *
            ((Fintype.card (Fin s → Fin n) : ℝ) * ((n : ℝ) ^ 2 / (s : ℝ))) := by
        rw [mul_pow, div_pow, hsq_s]; ring
      rw [h2]
      exact hcs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact le_of_sq_le_sq hsq_bd (by positivity)
  -- Combine `hsum_pt`, `hpast_bd`, `hfut_bd`!
  have hsum_err : ∑ v : Fin n, ∑ a : Fin q,
      ((∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errPast R S v a|) +
       (∑ R : Fin s → Fin n, ∑ S : Fin B → Fin s → Fin n, |errFut R v a|)) ≤
      (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
        (2 * (q : ℝ) / Real.sqrt (s : ℝ) * (n : ℝ) ^ 2) := by
    calc _ ≤ ∑ _v : Fin n, ∑ _a : Fin q,
            ((Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
              ((n : ℝ) / Real.sqrt (s : ℝ)) +
             (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
              ((n : ℝ) / Real.sqrt (s : ℝ))) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ =>
            add_le_add (hpast_bd v a) (hfut_bd v a)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have halg : 2 * ((Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
      (2 * (q : ℝ) / Real.sqrt (s : ℝ) * (n : ℝ) ^ 2)) +
      (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
        ((n : ℝ) ^ 2 / (2 * (B : ℝ))) =
      (Fintype.card (Fin s → Fin n) : ℝ) * (Fintype.card (Fin B → Fin s → Fin n) : ℝ) *
        ((4 * (q : ℝ) / Real.sqrt (s : ℝ) + 1 / (2 * (B : ℝ))) * (n : ℝ) ^ 2) := by ring
  linarith

theorem MaxTwoCSP.orderedSatVal_eq_sum {n q : ℕ} (I : MaxTwoCSP n q) (x : Fin n → Fin q) :
    I.orderedSatVal x =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, if I.P u v (x u) (x v) then 1 else 0 := by
  unfold MaxTwoCSP.orderedSatVal; rfl

theorem ksNumBlocks_pos (τ : ℝ) : 0 < ksNumBlocks τ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem le_ksNumBlocks (τ : ℝ) : 12 / τ ≤ (ksNumBlocks τ : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

theorem ksSampleSize_pos (q : ℕ) (τ : ℝ) : 0 < ksSampleSize q τ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem le_ksSampleSize (q : ℕ) (τ : ℝ) : (48 * (q : ℝ) / τ) ^ 2 ≤ (ksSampleSize q τ : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

theorem ksEvalSamples_pos (q : ℕ) (τ : ℝ) : 0 < ksEvalSamples q τ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem le_ksEvalSamples (q : ℕ) (τ : ℝ) :
    8 * ((ksSampleSize q τ : ℝ) * Real.log (q : ℝ) + 4) / τ ^ 2 ≤ (ksEvalSamples q τ : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

theorem ksEvalScore_eq_sum {n q B s m_eval : ℕ} (hq : 0 < q) (I : MaxTwoCSP n q)
    (R : Fin s → Fin n) (S : Fin B → Fin s → Fin n) (T : Fin m_eval → Fin n × Fin n)
    (y : Fin s → Fin q) :
    ksEvalScore hq I R S T y =
      ∑ i : Fin m_eval,
        if (T i).1 ≠ (T i).2 ∧
            I.P (T i).1 (T i).2 (ksCandidateAssign hq I R y S (T i).1)
              (ksCandidateAssign hq I R y S (T i).2) then 1 else 0 := by
  unfold ksEvalScore; rfl

theorem maxTwoCSPSampleAlgo_of_lt_one {n q : ℕ} (hq : 0 < q) {τ : ℝ} (hτ : τ < 1)
    (I : MaxTwoCSP n q)
    (ω : KSSample n (ksNumBlocks τ) (ksSampleSize q τ) (ksEvalSamples q τ)) :
    maxTwoCSPSampleAlgo hq τ I ω =
      ksCandidateAssign hq I ω.1 (ksBestGuess hq I ω.1 ω.2.1 ω.2.2) ω.2.1 := by
  unfold maxTwoCSPSampleAlgo
  simp [not_le.mpr hτ]

end KarpinskiSchudy

end Papers.arxiv_2110_11851
