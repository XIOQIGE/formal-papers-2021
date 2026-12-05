module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Georgios Piliouras,
   Kelly Spendlove, "Exploration-Exploitation in Multi-Agent Competition: Convergence with
   Bounded Rationality", arXiv:2106.12928 (v1), https://arxiv.org/abs/2106.12928. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2106_12928.Convergence
public import Papers.arxiv_2106_12928.QLearningDerivation
public import Papers.arxiv_2106_12928.TwoByTwoEdgeCase

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Network Game Examples, Logit-Plane Visualization, and Source Discrepancy Witnesses

Formalization of Section 5 (`experiments.tex`), Appendix C.1–C.2, Appendix C.4 (`alg:visual`),
and compiling counterexamples documenting the mathematical errata in `arXiv:2106.12928v1` for
Stefanos Leonardos, Georgios Piliouras, and Kelly Spendlove, *Exploration-Exploitation in
Multi-Agent Competition: Convergence with Bounded Rationality*, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12928.matchMismatchGame`,
  `Papers.arxiv_2106_12928.isZeroSum_matchMismatchGame`,
  `Papers.arxiv_2106_12928.isWeightedZeroSum_matchMismatchGame`,
  `Papers.arxiv_2106_12928.matchMismatchOddNashProfile`,
  `Papers.arxiv_2106_12928.isMixedNash_matchMismatchOddNashProfile`,
  `Papers.arxiv_2106_12928.matchMismatchGame_three_payoffs`,
  `Papers.arxiv_2106_12928.matchMismatchGame_unique_qre_and_convergence`: $(n+2)$-player
  match-mismatch network zero-sum polymatrix game (`\label{fig:network_zero_sum}`,
  `\eqref{eq:network}`), continuum of mixed Nash equilibria with distinct equilibrium payoffs for
  $n = 3$ and odd $n = 2m + 1$, and unique QRE with exponential convergence under positive
  exploration rates.
* `Papers.arxiv_2106_12928.rpsMatrix`, `Papers.arxiv_2106_12928.rpsGame`,
  `Papers.arxiv_2106_12928.rpsUniformProfile`,
  `Papers.arxiv_2106_12928.isMixedNash_rpsGame_iff`,
  `Papers.arxiv_2106_12928.isQRE_rpsGame_iff`: Rock-Paper-Scissors zero-sum structure, unique
  uniform mixed Nash equilibrium, and unique uniform QRE (`appendix_v2.tex:368-372`).
* `Papers.arxiv_2106_12928.ampsA`, `Papers.arxiv_2106_12928.ampsBCorrected`,
  `Papers.arxiv_2106_12928.ampsBPrinted`,
  `Papers.arxiv_2106_12928.isWeightedZeroSum_ampsCorrected`,
  `Papers.arxiv_2106_12928.tendsto_ampsCorrected_high_temp`: Asymmetric Matching Pennies
  (`experiments.tex:8-37`) weighted zero-sum property, unique Nash equilibrium, and high-$T_y$
  boundary convergence to $(0, (1 + e^{-2/5})^{-1})$.
* `Papers.arxiv_2106_12928.logit`, `Papers.arxiv_2106_12928.logitSlicePotential`,
  `Papers.arxiv_2106_12928.convexOn_logitSlicePotential`: Algorithm 1
  logit-plane dimension reduction (using Mathlib's `Real.sigmoid` and
  `ProbabilityTheory.binaryPrior`) and convexity of the KL Lyapunov potential slice.
* `Papers.arxiv_2106_12928.counterexample_prop_2by2_literal_inequality`,
  `Papers.arxiv_2106_12928.counterexample_amps_printed_matrices`,
  `Papers.arxiv_2106_12928.counterexample_prop_main_unrescaled`,
  `Papers.arxiv_2106_12928.counterexample_alg_visual_parentheses`: compiling formal
  counterexamples for the four source discrepancies in `arXiv:2106.12928v1`.
-/

public section

namespace Papers.arxiv_2106_12928

open Filter GameTheory InformationTheory Matrix ProbabilityTheory Set Topology
open scoped BigOperators

/-! ### 1. Match-mismatch network zero-sum polymatrix game (`\eqref{eq:network}`) -/

/-- Action index type for the $(n+2)$-player match-mismatch network game: dummy players
$d_1$ (`0`) and $d_2$ (`n + 1`) have $1$ pure action (`Fin 1`), while players $p_1, \dots, p_n$
(`1 ≤ k.val ≤ n`) have $2$ pure actions (`Fin 2`, representing $\{H, T\}$). -/
abbrev MatchMismatchAction (n : ℕ) (k : Fin (n + 2)) : Type :=
  if k.val = 0 ∨ k.val = n + 1 then Fin 1 else Fin 2

instance instFintypeMatchMismatchAction (n : ℕ) (k : Fin (n + 2)) :
    Fintype (MatchMismatchAction n k) := by
  dsimp [MatchMismatchAction]
  split_ifs <;> infer_instance

/-- Action sign $+1$ for $H$ and $-1$ for $T$: dummy $d_1$ (`0`) plays $H$ ($+1$), dummy $d_2$
(`n + 1`) plays $T$ ($-1$), and active players $p_1, \dots, p_n$ play $+1$ on `0` ($H$) and $-1$ on
`1` ($T$). -/
noncomputable def matchMismatchSign (n : ℕ) (k : Fin (n + 2)) (a : MatchMismatchAction n k) : ℝ :=
  if h0 : k.val = 0 then 1
  else if hn : k.val = n + 1 then -1
  else
    let a' : Fin 2 := cast (by simp [MatchMismatchAction, h0, hn]) a
    if a' = 0 then 1 else -1

private lemma matchMismatchSign_zero (n : ℕ) (a : MatchMismatchAction n 0) :
    matchMismatchSign n 0 a = 1 := by
  simp [matchMismatchSign]

private lemma matchMismatchSign_last (n : ℕ) (a : MatchMismatchAction n (Fin.last (n + 1))) :
    matchMismatchSign n (Fin.last (n + 1)) a = -1 := by
  simp [matchMismatchSign]

private lemma matchMismatchSign_inner (n : ℕ) (k : Fin (n + 2))
    (h0 : k.val ≠ 0) (hn : k.val ≠ n + 1) (a : Fin 2) :
    matchMismatchSign n k (cast (by simp [MatchMismatchAction, h0, hn]) a) =
      if a = 0 then 1 else -1 := by
  simp [matchMismatchSign, h0, hn]

/-- Path graph $d_1 - p_1 - \dots - p_n - d_2$ on `Fin (n + 2)` (for `n ≥ 1`, consecutive vertices
are adjacent; for `n = 0`, no edges are present). -/
def matchMismatchGraph (n : ℕ) : SimpleGraph (Fin (n + 2)) where
  Adj u v := n ≠ 0 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance instDecidableRelMatchMismatchGraph (n : ℕ) :
    DecidableRel (matchMismatchGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (n ≠ 0 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)))

/-- Pairwise payoff matrix for the match-mismatch network game (`\eqref{eq:network}`): each agent
receives $+1$ ($-1$) when matching (mismatching) its successor `u.val + 1 = v.val`, and $+1$ ($-1$)
when mismatching (matching) its predecessor `v.val + 1 = u.val`. -/
noncomputable def matchMismatchPayoff (n : ℕ) (u v : Fin (n + 2)) :
    Matrix (MatchMismatchAction n u) (MatchMismatchAction n v) ℝ :=
  Matrix.of fun a b ↦
    if u.val + 1 = v.val then matchMismatchSign n u a * matchMismatchSign n v b
    else if v.val + 1 = u.val then -(matchMismatchSign n u a * matchMismatchSign n v b)
    else 0

/-- The $(n + 2)$-player match-mismatch network zero-sum polymatrix game
(`\label{fig:network_zero_sum}`, `\eqref{eq:network}`). -/
noncomputable def matchMismatchGame (n : ℕ) :
    PolymatrixGame (Fin (n + 2)) (MatchMismatchAction n) where
  graph := matchMismatchGraph n
  payoffMatrix := matchMismatchPayoff n

@[simp]
private theorem matchMismatchGame_graph (n : ℕ) :
    (matchMismatchGame n).graph = matchMismatchGraph n := rfl

/-- Every edge payoff pair in `matchMismatchGame n` is zero-sum. -/
theorem matchMismatchPayoff_skew (n : ℕ) (u v : Fin (n + 2))
    (a : MatchMismatchAction n u) (b : MatchMismatchAction n v) :
    matchMismatchPayoff n u v a b + matchMismatchPayoff n v u b a = 0 := by
  simp only [matchMismatchPayoff, Matrix.of_apply]
  by_cases h1 : u.val + 1 = v.val
  · have h2 : ¬ v.val + 1 = u.val := by omega
    simp only [h1, h2, ↓reduceIte]
    ring
  · by_cases h2 : v.val + 1 = u.val
    · simp only [h1, h2, ↓reduceIte]
      ring
    · simp only [h1, h2, ↓reduceIte, add_zero]

/-- `matchMismatchGame n` is an unweighted zero-sum polymatrix game for all `n : ℕ`. -/
theorem isZeroSum_matchMismatchGame (n : ℕ) : (matchMismatchGame n).IsZeroSum := by
  classical
  rw [(matchMismatchGame n).isZeroSum_iff_edgeFinset]
  intro x _
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk, matchMismatchGame, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ x v j * (matchMismatchPayoff n v u j i * x u i)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hskew := matchMismatchPayoff_skew n u v i j
    linear_combination x u i * x v j * hskew

/-- `matchMismatchGame n` is a weighted zero-sum polymatrix game with unit weights `fun _ ↦ 1`. -/
theorem isWeightedZeroSum_matchMismatchGame (n : ℕ) :
    IsWeightedZeroSum (matchMismatchGame n) (fun _ ↦ 1) := by
  rw [isWeightedZeroSum_iff]
  refine ⟨fun _ ↦ zero_lt_one, fun x hx ↦ ?_⟩
  simp only [one_mul]
  exact (PolymatrixGame.isZeroSum_iff.mp (isZeroSum_matchMismatchGame n)) x
    (mem_mixedProfiles_iff.mp hx)

private instance instNonemptyMatchMismatchAction (n : ℕ) (k : Fin (n + 2)) :
    Nonempty (MatchMismatchAction n k) := by
  dsimp [MatchMismatchAction]
  split_ifs <;> infer_instance

/-- Application of Theorem 4.1 to `matchMismatchGame n`: for any positive
exploration rates `T`, there exists a unique QRE and every interior trajectory converges to it
exponentially fast. -/
theorem matchMismatchGame_unique_qre_and_convergence (n : ℕ) {T : Fin (n + 2) → ℝ}
    (hT : ∀ k, 0 < T k) :
    ∃! p, IsQRE (matchMismatchGame n) T p ∧
      ∀ x, IsQLearningTrajectory (matchMismatchGame n) T x →
        Tendsto x atTop (nhds p) := by
  obtain ⟨p, hp, huniq⟩ :=
    existsUnique_isQRE_of_isWeightedZeroSum (isWeightedZeroSum_matchMismatchGame n) hT
  exact ⟨p, ⟨hp, fun x hx ↦ tendsto_qLearningTrajectory_qre
    (isWeightedZeroSum_matchMismatchGame n) hT hp hx⟩, fun p' ⟨hp', _⟩ ↦ huniq p' hp'⟩

private noncomputable def mmInnerStrategy (n : ℕ) (k : Fin (n + 2))
    (h0 : k.val ≠ 0) (hn : k.val ≠ n + 1) (v : Fin 2 → ℝ) : MatchMismatchAction n k → ℝ :=
  fun a ↦ v (cast (by simp [MatchMismatchAction, h0, hn]) a)

private lemma mmInnerStrategy_cast {n : ℕ} {k : Fin (n + 2)}
    (h0 : k.val ≠ 0) (hn : k.val ≠ n + 1) (v : Fin 2 → ℝ) (j : Fin 2) :
    mmInnerStrategy n k h0 hn v (cast (by simp [MatchMismatchAction, h0, hn]) j) = v j := by
  dsimp only [mmInnerStrategy]
  rw [cast_cast, cast_eq]

private lemma isProbDist_mmInnerStrategy {n : ℕ} {k : Fin (n + 2)}
    (h0 : k.val ≠ 0) (hn : k.val ≠ n + 1) {v : Fin 2 → ℝ} (hv : IsProbDist v) :
    IsProbDist (mmInnerStrategy n k h0 hn v) := by
  have h1 : ∀ a : MatchMismatchAction n k, 0 ≤ mmInnerStrategy n k h0 hn v a := fun a ↦
    hv.nonneg _
  have h2 : ∑ a : MatchMismatchAction n k, mmInnerStrategy n k h0 hn v a = 1 := by
    let e : MatchMismatchAction n k ≃ Fin 2 := Equiv.cast (by simp [MatchMismatchAction, h0, hn])
    rw [← Equiv.sum_comp e.symm (mmInnerStrategy n k h0 hn v)]
    have hsum : ∀ j : Fin 2, mmInnerStrategy n k h0 hn v (e.symm j) = v j := fun j ↦
      mmInnerStrategy_cast h0 hn v j
    simp_rw [hsum]
    exact hv.sum_eq_one
  exact isProbDist_iff.mpr ⟨h1, h2⟩

/-- Continuum family of mixed-strategy profiles for the odd-length match-mismatch network game
($n = 2m + 1$): dummy players play their unique pure actions, odd active players $p_1, p_3, \dots,
p_{2m+1}$ play pure $T$ (`binaryPrior 0`), and even active players $p_2, p_4, \dots, p_{2m}$ play
`(α, 1 - α)` (`binaryPrior α`). -/
noncomputable def matchMismatchOddNashProfile (m : ℕ) (α : ℝ) :
    ∀ k : Fin ((2 * m + 1) + 2), MatchMismatchAction (2 * m + 1) k → ℝ :=
  fun k ↦
    if h0 : k.val = 0 then fun _ ↦ 1
    else if hn : k.val = (2 * m + 1) + 1 then fun _ ↦ 1
    else if Even k.val then mmInnerStrategy (2 * m + 1) k h0 hn (binaryPrior α)
    else mmInnerStrategy (2 * m + 1) k h0 hn (binaryPrior 0)

private lemma sum_mmInnerStrategy_sign {n : ℕ} {k : Fin (n + 2)}
    (h0 : k.val ≠ 0) (hn : k.val ≠ n + 1) (u : ℝ) :
    ∑ b : MatchMismatchAction n k,
      matchMismatchSign n k b * mmInnerStrategy n k h0 hn (binaryPrior u) b = 2 * u - 1 := by
  let e : MatchMismatchAction n k ≃ Fin 2 := Equiv.cast (by simp [MatchMismatchAction, h0, hn])
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ j : Fin 2,
      matchMismatchSign n k (e.symm j) * mmInnerStrategy n k h0 hn (binaryPrior u) (e.symm j) =
        (if j = 0 then 1 else -1) * binaryPrior u j := fun j ↦ by
    change matchMismatchSign n k (cast (by simp [MatchMismatchAction, h0, hn]) j) *
        mmInnerStrategy n k h0 hn (binaryPrior u)
          (cast (by simp [MatchMismatchAction, h0, hn]) j) =
      (if j = 0 then 1 else -1) * binaryPrior u j
    rw [matchMismatchSign_inner n k h0 hn j, mmInnerStrategy_cast h0 hn (binaryPrior u) j]
  simp_rw [hterm]
  rw [Fin.sum_univ_two]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [binaryPrior_zero, binaryPrior_one, ↓reduceIte, hne]
  ring

private lemma matchMismatchOddNashProfile_sign_sum (m : ℕ) (α : ℝ)
    (k : Fin ((2 * m + 1) + 2)) :
    ∑ b : MatchMismatchAction (2 * m + 1) k,
      matchMismatchSign (2 * m + 1) k b * matchMismatchOddNashProfile m α k b =
      if k.val = 0 then 1
      else if k.val = (2 * m + 1) + 1 then -1
      else if Even k.val then 2 * α - 1
      else -1 := by
  dsimp only [matchMismatchOddNashProfile]
  by_cases h0 : k.val = 0
  · have hk0 : k = 0 := Fin.ext h0
    subst hk0
    have heq : MatchMismatchAction (2 * m + 1) 0 = Fin 1 := by simp [MatchMismatchAction]
    simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single (cast heq.symm 0)]
    · simp [matchMismatchSign_zero]
    · intro b _ hb
      exfalso; apply hb
      have hcard : Fintype.card (MatchMismatchAction (2 * m + 1) 0) = 1 := by
        rw [Fintype.card_congr (Equiv.cast heq)]; simp
      exact Fintype.card_le_one_iff.mp hcard.le _ _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · by_cases hn : k.val = (2 * m + 1) + 1
    · have hk_last : k = Fin.last ((2 * m + 1) + 1) := Fin.ext hn
      subst hk_last
      have heq : MatchMismatchAction (2 * m + 1) (Fin.last ((2 * m + 1) + 1)) = Fin 1 := by
        simp [MatchMismatchAction]
      have hn' : (Fin.last ((2 * m + 1) + 1)).val = (2 * m + 1) + 1 := by simp
      simp only [hn', ↓reduceDIte]
      rw [Finset.sum_eq_single (cast heq.symm 0)]
      · simp [matchMismatchSign_last]
      · intro b _ hb
        exfalso; apply hb
        have hcard : Fintype.card (MatchMismatchAction (2 * m + 1)
            (Fin.last ((2 * m + 1) + 1))) = 1 := by
          rw [Fintype.card_congr (Equiv.cast heq)]; simp
        exact Fintype.card_le_one_iff.mp hcard.le _ _
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp only [h0, hn, ↓reduceDIte, ↓reduceIte]
      by_cases hev : Even k.val
      · simp only [hev, ↓reduceIte, sum_mmInnerStrategy_sign h0 hn α]
      · simp only [hev, ↓reduceIte, sum_mmInnerStrategy_sign h0 hn 0]; ring

private lemma even_add_one_iff_not_even (r : ℕ) : Even (r + 1) ↔ ¬ Even r := by
  rw [Nat.even_add_one]

private lemma matchMismatchOddNashProfile_inner_reward (m : ℕ) (α : ℝ)
    (k k_prev k_next : Fin ((2 * m + 1) + 2))
    (hprev : k_prev.val + 1 = k.val) (hnext : k.val + 1 = k_next.val) :
    ∀ a : MatchMismatchAction (2 * m + 1) k,
      (matchMismatchGame (2 * m + 1)).pureActionReward k (matchMismatchOddNashProfile m α) a =
        matchMismatchSign (2 * m + 1) k a *
          ((∑ b : MatchMismatchAction (2 * m + 1) k_next,
              matchMismatchSign (2 * m + 1) k_next b *
                matchMismatchOddNashProfile m α k_next b) -
           (∑ b : MatchMismatchAction (2 * m + 1) k_prev,
              matchMismatchSign (2 * m + 1) k_prev b *
                matchMismatchOddNashProfile m α k_prev b)) := by
  classical
  have hnbrs : Finset.univ.filter (fun l ↦ (matchMismatchGame (2 * m + 1)).graph.Adj k l) =
      {k_prev, k_next} := by
    ext l
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, matchMismatchGame_graph, matchMismatchGraph, Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, h | h⟩ <;> [right; left] <;> omega
    · rintro (h | h) <;> refine ⟨by omega, ?_⟩ <;> [right; left] <;> omega
  have hprev_ne_next : k_prev ≠ k_next := fun h ↦ by have := congrArg Fin.val h; omega
  intro a
  rw [PolymatrixGame.pureActionReward_eq_sum, hnbrs, Finset.sum_pair hprev_ne_next]
  have h1 : ¬ (k.val + 1 = k_prev.val) := by omega
  have t_prev :
      ∑ b : MatchMismatchAction (2 * m + 1) k_prev,
        (matchMismatchGame (2 * m + 1)).payoffMatrix k k_prev a b *
          matchMismatchOddNashProfile m α k_prev b =
      -(matchMismatchSign (2 * m + 1) k a *
        ∑ b : MatchMismatchAction (2 * m + 1) k_prev,
          matchMismatchSign (2 * m + 1) k_prev b *
            matchMismatchOddNashProfile m α k_prev b) := by
    simp only [matchMismatchGame, matchMismatchPayoff, Matrix.of_apply, h1, hprev, ↓reduceIte]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have t_next :
      ∑ b : MatchMismatchAction (2 * m + 1) k_next,
        (matchMismatchGame (2 * m + 1)).payoffMatrix k k_next a b *
          matchMismatchOddNashProfile m α k_next b =
      matchMismatchSign (2 * m + 1) k a *
        ∑ b : MatchMismatchAction (2 * m + 1) k_next,
          matchMismatchSign (2 * m + 1) k_next b *
            matchMismatchOddNashProfile m α k_next b := by
    simp only [matchMismatchGame, matchMismatchPayoff, Matrix.of_apply, hnext, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  change ∑ b : MatchMismatchAction (2 * m + 1) k_prev,
      (matchMismatchGame (2 * m + 1)).payoffMatrix k k_prev a b *
        matchMismatchOddNashProfile m α k_prev b +
    ∑ b : MatchMismatchAction (2 * m + 1) k_next,
      (matchMismatchGame (2 * m + 1)).payoffMatrix k k_next a b *
        matchMismatchOddNashProfile m α k_next b = _
  rw [t_prev, t_next]
  ring

private lemma isMixedNash_matchMismatchOddNashProfile_inner (m : ℕ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (k k_prev k_next : Fin ((2 * m + 1) + 2)) (i : MatchMismatchAction (2 * m + 1) k)
    (h0 : k.val ≠ 0) (hn : k.val ≠ (2 * m + 1) + 1)
    (hprev_eq : k_prev.val + 1 = k.val) (hnext_eq : k.val + 1 = k_next.val) :
    (matchMismatchGame (2 * m + 1)).pureActionReward k (matchMismatchOddNashProfile m α) i ≤
      (matchMismatchGame (2 * m + 1)).mixedPayoff k (matchMismatchOddNashProfile m α) := by
  have hk_gt : 0 < k.val := Nat.pos_of_ne_zero h0
  have hrew := matchMismatchOddNashProfile_inner_reward m α k k_prev k_next hprev_eq hnext_eq
  have hprev_sum := matchMismatchOddNashProfile_sign_sum m α k_prev
  have hnext_sum := matchMismatchOddNashProfile_sign_sum m α k_next
  by_cases hev : Even k.val
  · have hprev_odd : ¬ Even k_prev.val := by
      intro h
      exact (even_add_one_iff_not_even (k.val - 1)).mp
        (by simpa [Nat.sub_add_cancel hk_gt] using hev)
        (by simpa [show k_prev.val = k.val - 1 by omega] using h)
    have hnext_odd : ¬ Even k_next.val := by
      rw [← hnext_eq]
      exact fun h ↦ (even_add_one_iff_not_even k.val).mp h hev
    have hprev_val : (∑ b : MatchMismatchAction (2 * m + 1) k_prev,
        matchMismatchSign (2 * m + 1) k_prev b *
          matchMismatchOddNashProfile m α k_prev b) = -1 := by
      rw [hprev_sum]
      have hp0 : k_prev.val ≠ 0 := by
        intro heq0
        have hk1 : k.val = 1 := by omega
        rw [hk1] at hev; exact (by decide : ¬ Even 1) hev
      have hpn : k_prev.val ≠ (2 * m + 1) + 1 := by omega
      simp [hp0, hpn, hprev_odd]
    have hnext_val : (∑ b : MatchMismatchAction (2 * m + 1) k_next,
        matchMismatchSign (2 * m + 1) k_next b *
          matchMismatchOddNashProfile m α k_next b) = -1 := by
      rw [hnext_sum]; by_cases hnn : k_next.val = (2 * m + 1) + 1
      · simp [hnn]
      · have hn0 : k_next.val ≠ 0 := by omega
        simp [hn0, hnn, hnext_odd]
    have hrew_zero : ∀ a, (matchMismatchGame (2 * m + 1)).pureActionReward k
        (matchMismatchOddNashProfile m α) a = 0 := fun a ↦ by
      rw [hrew a, hprev_val, hnext_val]; ring
    rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct, hrew_zero i]
    simp [hrew_zero]
  · have hprev_val : (∑ b : MatchMismatchAction (2 * m + 1) k_prev,
        matchMismatchSign (2 * m + 1) k_prev b * matchMismatchOddNashProfile m α k_prev b) =
        if k_prev.val = 0 then 1 else 2 * α - 1 := by
      rw [hprev_sum]; by_cases hp0 : k_prev.val = 0
      · simp [hp0]
      · have hpn : k_prev.val ≠ (2 * m + 1) + 1 := by omega
        have hpev : Even k_prev.val := by
          have hkprev : k_prev.val = k.val - 1 := by omega
          rw [hkprev]
          by_contra hodd
          exact hev (by simpa [Nat.sub_add_cancel hk_gt] using
            (even_add_one_iff_not_even (k.val - 1)).mpr hodd)
        simp [hp0, hpn, hpev]
    have hnext_val : (∑ b : MatchMismatchAction (2 * m + 1) k_next,
        matchMismatchSign (2 * m + 1) k_next b * matchMismatchOddNashProfile m α k_next b) =
        if k_next.val = (2 * m + 1) + 1 then -1 else 2 * α - 1 := by
      rw [hnext_sum]; by_cases hnn : k_next.val = (2 * m + 1) + 1
      · simp [hnn]
      · have hn0 : k_next.val ≠ 0 := by omega
        have hnev : Even k_next.val := by
          rw [← hnext_eq]
          exact (even_add_one_iff_not_even k.val).mpr hev
        simp [hn0, hnn, hnev]
    have hdiff_le : (∑ b : MatchMismatchAction (2 * m + 1) k_next,
        matchMismatchSign (2 * m + 1) k_next b * matchMismatchOddNashProfile m α k_next b) -
        (∑ b : MatchMismatchAction (2 * m + 1) k_prev,
          matchMismatchSign (2 * m + 1) k_prev b *
            matchMismatchOddNashProfile m α k_prev b) ≤ 0 := by
      rw [hprev_val, hnext_val]
      by_cases hp0 : k_prev.val = 0 <;> by_cases hnn : k_next.val = (2 * m + 1) + 1 <;>
        simp only [hp0, hnn, ↓reduceIte] <;> linarith [hα.1, hα.2]
    have heq_act : MatchMismatchAction (2 * m + 1) k = Fin 2 := by
      simp [MatchMismatchAction, h0, hn]
    have hsign_i : matchMismatchSign (2 * m + 1) k i = -1 ∨
        matchMismatchSign (2 * m + 1) k i = 1 := by
      let j : Fin 2 := cast heq_act i
      have hi_eq : i = cast heq_act.symm j := by simp [j]
      rw [hi_eq, matchMismatchSign_inner (2 * m + 1) k h0 hn]
      by_cases hj : j = 0
      · right; simp [hj]
      · left; simp [hj]
    have hprof_sum : ∑ b : MatchMismatchAction (2 * m + 1) k,
        matchMismatchOddNashProfile m α k b * matchMismatchSign (2 * m + 1) k b = -1 := by
      have hs := matchMismatchOddNashProfile_sign_sum m α k
      simp only [h0, hn, hev, ↓reduceIte] at hs
      simpa only [mul_comm] using hs
    rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct]
    simp_rw [hrew, ← mul_assoc]
    rw [← Finset.sum_mul, hprof_sum]
    rcases hsign_i with hs | hs
    · rw [hs]
    · rw [hs]; linarith

/-- Every profile `matchMismatchOddNashProfile m α` with `α ∈ [0, 1]` is a mixed Nash equilibrium
of `matchMismatchGame (2 * m + 1)` (`experiments.tex:78`, `appendix_v2.tex:526`). -/
theorem isMixedNash_matchMismatchOddNashProfile (m : ℕ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (matchMismatchGame (2 * m + 1)).IsMixedNash (matchMismatchOddNashProfile m α) := by
  rw [PolymatrixGame.isMixedNash_iff_pure]
  have hp : ∀ k, IsProbDist (matchMismatchOddNashProfile m α k) := by
    intro k
    dsimp only [matchMismatchOddNashProfile]
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
      have heq : MatchMismatchAction (2 * m + 1) k = Fin 1 := by simp [MatchMismatchAction, h0]
      have hcard : Fintype.card (MatchMismatchAction (2 * m + 1) k) = 1 := by
        rw [Fintype.card_congr (Equiv.cast heq)]; simp
      rw [isProbDist_iff]
      refine ⟨fun _ ↦ zero_le_one, ?_⟩
      rw [Finset.sum_eq_single (cast heq.symm 0)
        (fun b _ hb ↦ (hb (Fintype.card_le_one_iff.mp hcard.le b _)).elim)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    · by_cases hn : k.val = (2 * m + 1) + 1
      · simp only [hn, ↓reduceDIte]
        have heq : MatchMismatchAction (2 * m + 1) k = Fin 1 := by simp [MatchMismatchAction, hn]
        have hcard : Fintype.card (MatchMismatchAction (2 * m + 1) k) = 1 := by
          rw [Fintype.card_congr (Equiv.cast heq)]; simp
        rw [isProbDist_iff]
        refine ⟨fun _ ↦ zero_le_one, ?_⟩
        rw [Finset.sum_eq_single (cast heq.symm 0)
          (fun b _ hb ↦ (hb (Fintype.card_le_one_iff.mp hcard.le b _)).elim)
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
        split_ifs <;> rfl
      · simp only [h0, hn, ↓reduceDIte]
        by_cases hev : Even k.val
        · simp only [hev, ↓reduceIte]
          exact isProbDist_mmInnerStrategy h0 hn (isProbDist_binaryPrior hα.1 hα.2)
        · simp only [hev, ↓reduceIte]
          exact isProbDist_mmInnerStrategy h0 hn (isProbDist_binaryPrior le_rfl zero_le_one)
  refine ⟨hp, fun k i ↦ ?_⟩
  by_cases h0 : k.val = 0
  · have hcard : Fintype.card (MatchMismatchAction (2 * m + 1) k) = 1 := by
      rw [Fintype.card_congr (Equiv.cast (by simp [MatchMismatchAction, h0] :
        MatchMismatchAction (2 * m + 1) k = Fin 1))]; simp
    rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ (hb (Fintype.card_le_one_iff.mp hcard.le b i)).elim)
      (fun hm ↦ (hm (Finset.mem_univ i)).elim)]
    have hk_one : matchMismatchOddNashProfile m α k i = 1 := by
      simp [matchMismatchOddNashProfile, h0]
    rw [hk_one, one_mul]
  by_cases hn : k.val = (2 * m + 1) + 1
  · have hcard : Fintype.card (MatchMismatchAction (2 * m + 1) k) = 1 := by
      rw [Fintype.card_congr (Equiv.cast (by simp [MatchMismatchAction, hn] :
        MatchMismatchAction (2 * m + 1) k = Fin 1))]; simp
    rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ (hb (Fintype.card_le_one_iff.mp hcard.le b i)).elim)
      (fun hm ↦ (hm (Finset.mem_univ i)).elim)]
    have hk_one : matchMismatchOddNashProfile m α k i = 1 := by
      simp [matchMismatchOddNashProfile, hn]
    rw [hk_one, one_mul]
  have hk_lt : k.val + 1 < (2 * m + 1) + 2 := by omega
  have hk_gt : 0 < k.val := Nat.pos_of_ne_zero h0
  exact isMixedNash_matchMismatchOddNashProfile_inner m hα k ⟨k.val - 1, by omega⟩
    ⟨k.val + 1, hk_lt⟩ i h0 hn (by dsimp; omega) rfl

private lemma matchMismatchGame_three_mixedPayoff_of_even_odd (α : ℝ) (k k_prev k_next : Fin 5)
    (hprev : k_prev.val + 1 = k.val) (hnext : k.val + 1 = k_next.val) :
    (matchMismatchGame 3).mixedPayoff k (matchMismatchOddNashProfile 1 α) =
      (∑ b : MatchMismatchAction 3 k,
          matchMismatchOddNashProfile 1 α k b * matchMismatchSign 3 k b) *
        ((∑ b : MatchMismatchAction 3 k_next,
            matchMismatchSign 3 k_next b * matchMismatchOddNashProfile 1 α k_next b) -
         (∑ b : MatchMismatchAction 3 k_prev,
            matchMismatchSign 3 k_prev b * matchMismatchOddNashProfile 1 α k_prev b)) := by
  classical
  have hnbr : Finset.univ.filter (fun l ↦ (matchMismatchGame 3).graph.Adj k l) =
      {k_prev, k_next} := by
    ext l
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, matchMismatchGame, matchMismatchGraph, Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, h | h⟩ <;> [right; left] <;> omega
    · rintro (h | h) <;> refine ⟨by norm_num, ?_⟩ <;> [right; left] <;> omega
  have hpne : k_prev ≠ k_next := fun h ↦ by have := congrArg Fin.val h; omega
  rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct]
  have hrew : ∀ a : MatchMismatchAction 3 k,
      (matchMismatchGame 3).pureActionReward k (matchMismatchOddNashProfile 1 α) a =
        matchMismatchSign 3 k a *
          ((∑ b : MatchMismatchAction 3 k_next,
              matchMismatchSign 3 k_next b * matchMismatchOddNashProfile 1 α k_next b) -
           (∑ b : MatchMismatchAction 3 k_prev,
              matchMismatchSign 3 k_prev b * matchMismatchOddNashProfile 1 α k_prev b)) := by
    intro a
    rw [PolymatrixGame.pureActionReward_eq_sum, hnbr, Finset.sum_pair hpne]
    have h1 : ¬ (k.val + 1 = k_prev.val) := by omega
    have t_prev :
        ∑ b : MatchMismatchAction 3 k_prev,
          (matchMismatchGame 3).payoffMatrix k k_prev a b *
            matchMismatchOddNashProfile 1 α k_prev b =
        -(matchMismatchSign 3 k a *
          ∑ b : MatchMismatchAction 3 k_prev,
            matchMismatchSign 3 k_prev b * matchMismatchOddNashProfile 1 α k_prev b) := by
      simp only [matchMismatchGame, matchMismatchPayoff, Matrix.of_apply, h1, hprev, ↓reduceIte]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    have t_next :
        ∑ b : MatchMismatchAction 3 k_next,
          (matchMismatchGame 3).payoffMatrix k k_next a b *
            matchMismatchOddNashProfile 1 α k_next b =
        matchMismatchSign 3 k a *
          ∑ b : MatchMismatchAction 3 k_next,
            matchMismatchSign 3 k_next b * matchMismatchOddNashProfile 1 α k_next b := by
      simp only [matchMismatchGame, matchMismatchPayoff, Matrix.of_apply, hnext, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    change ∑ b : MatchMismatchAction 3 k_prev,
        (matchMismatchGame 3).payoffMatrix k k_prev a b *
          matchMismatchOddNashProfile 1 α k_prev b +
      ∑ b : MatchMismatchAction 3 k_next,
        (matchMismatchGame 3).payoffMatrix k k_next a b *
          matchMismatchOddNashProfile 1 α k_next b = _
    rw [t_prev, t_next]
    ring
  simp_rw [hrew, ← mul_assoc, ← Finset.sum_mul]

/-- Payoff formulas for the $n = 3$ match-mismatch network game along the continuum of Nash
equilibria `matchMismatchOddNashProfile 1 α` (`appendix_v2.tex:526`): agent $p_2$ (`2`) receives
$0$, agent $p_1$ (`1`) receives $2 - 2\alpha$, agent $p_3$ (`3`) receives $2\alpha$, and their
payoffs sum to $2$. -/
theorem matchMismatchGame_three_payoffs (α : ℝ) :
    (matchMismatchGame 3).mixedPayoff 1 (matchMismatchOddNashProfile 1 α) = 2 - 2 * α ∧
    (matchMismatchGame 3).mixedPayoff 2 (matchMismatchOddNashProfile 1 α) = 0 ∧
    (matchMismatchGame 3).mixedPayoff 3 (matchMismatchOddNashProfile 1 α) = 2 * α ∧
    (matchMismatchGame 3).mixedPayoff 1 (matchMismatchOddNashProfile 1 α) +
      (matchMismatchGame 3).mixedPayoff 3 (matchMismatchOddNashProfile 1 α) = 2 := by
  have hs0 : (∑ b : MatchMismatchAction 3 0,
      matchMismatchSign 3 0 b * matchMismatchOddNashProfile 1 α 0 b) = 1 := by
    have hs := matchMismatchOddNashProfile_sign_sum 1 α 0
    simpa only [Fin.val_zero, ↓reduceIte] using hs
  have hs1 : (∑ b : MatchMismatchAction 3 1,
      matchMismatchSign 3 1 b * matchMismatchOddNashProfile 1 α 1 b) = -1 := by
    have hs := matchMismatchOddNashProfile_sign_sum 1 α 1
    have h10 : (1 : Fin 5).val ≠ 0 := by decide
    have h14 : (1 : Fin 5).val ≠ 4 := by decide
    have h1ev : ¬ Even (1 : Fin 5).val := by decide
    simpa only [h10, h14, h1ev, ↓reduceIte] using hs
  have hs2 : (∑ b : MatchMismatchAction 3 2,
      matchMismatchSign 3 2 b * matchMismatchOddNashProfile 1 α 2 b) = 2 * α - 1 := by
    have hs := matchMismatchOddNashProfile_sign_sum 1 α 2
    have h20 : (2 : Fin 5).val ≠ 0 := by decide
    have h24 : (2 : Fin 5).val ≠ 4 := by decide
    have h2ev : Even (2 : Fin 5).val := by decide
    simpa only [h20, h24, h2ev, ↓reduceIte] using hs
  have hs3 : (∑ b : MatchMismatchAction 3 3,
      matchMismatchSign 3 3 b * matchMismatchOddNashProfile 1 α 3 b) = -1 := by
    have hs := matchMismatchOddNashProfile_sign_sum 1 α 3
    have h30 : (3 : Fin 5).val ≠ 0 := by decide
    have h34 : (3 : Fin 5).val ≠ 4 := by decide
    have h3ev : ¬ Even (3 : Fin 5).val := by decide
    simpa only [h30, h34, h3ev, ↓reduceIte] using hs
  have hs4 : (∑ b : MatchMismatchAction 3 4,
      matchMismatchSign 3 4 b * matchMismatchOddNashProfile 1 α 4 b) = -1 := by
    have hs := matchMismatchOddNashProfile_sign_sum 1 α 4
    change _ = if (4 : ℕ) = 0 then 1 else if (4 : ℕ) = (2 * 1 + 1) + 1 then -1
      else if Even (4 : ℕ) then 2 * α - 1 else -1 at hs
    simpa using hs
  have hs1' : (∑ b : MatchMismatchAction 3 1,
      matchMismatchOddNashProfile 1 α 1 b * matchMismatchSign 3 1 b) = -1 := by
    simpa only [mul_comm] using hs1
  have hs3' : (∑ b : MatchMismatchAction 3 3,
      matchMismatchOddNashProfile 1 α 3 b * matchMismatchSign 3 3 b) = -1 := by
    simpa only [mul_comm] using hs3
  have h1 : (matchMismatchGame 3).mixedPayoff 1 (matchMismatchOddNashProfile 1 α) = 2 - 2 * α := by
    rw [matchMismatchGame_three_mixedPayoff_of_even_odd α 1 0 2 rfl rfl, hs1', hs2, hs0]
    ring
  have h2 : (matchMismatchGame 3).mixedPayoff 2 (matchMismatchOddNashProfile 1 α) = 0 := by
    rw [matchMismatchGame_three_mixedPayoff_of_even_odd α 2 1 3 rfl rfl, hs3, hs1]
    ring
  have h3 : (matchMismatchGame 3).mixedPayoff 3 (matchMismatchOddNashProfile 1 α) = 2 * α := by
    rw [matchMismatchGame_three_mixedPayoff_of_even_odd α 3 2 4 rfl rfl, hs3', hs4, hs2]
    ring
  exact ⟨h1, h2, h3, by linarith⟩

/-! ### 2. Rock-Paper-Scissors (`appendix_v2.tex:368-372`) and AMPs (`experiments.tex:8-37`) -/

/-- Rock-Paper-Scissors payoff matrix (`appendix_v2.tex:370`). -/
def rpsMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]

/-- Two-player Rock-Paper-Scissors polymatrix game with $\mathbf{B} = -\mathbf{A}^\top$. -/
def rpsGame : PolymatrixGame (Fin 2) (fun _ ↦ Fin 3) where
  graph := ⊤
  payoffMatrix := ![![0, rpsMatrix], ![-rpsMatrixᵀ, 0]]

/-- Uniform strategy profile `((1/3, 1/3, 1/3), (1/3, 1/3, 1/3))` for Rock-Paper-Scissors. -/
noncomputable def rpsUniformProfile : ∀ _ : Fin 2, Fin 3 → ℝ :=
  fun _ _ ↦ 1 / 3

/-- Skew-symmetry `-rpsMatrixᵀ = rpsMatrix`. -/
theorem neg_rpsMatrix_transpose : -rpsMatrixᵀ = rpsMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpsMatrix]

@[simp]
private theorem rpsGame_graph : rpsGame.graph = ⊤ := rfl

private lemma rpsGame_filter_zero [DecidablePred (rpsGame.graph.Adj 0)] :
    Finset.univ.filter (fun l ↦ rpsGame.graph.Adj 0 l) = {1} := by
  ext l
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, rpsGame_graph, SimpleGraph.top_adj, ne_eq]
  constructor
  · intro h; fin_cases l
    · exact absurd rfl h
    · rfl
  · intro h; rw [h]; decide

private lemma rpsGame_filter_one [DecidablePred (rpsGame.graph.Adj 1)] :
    Finset.univ.filter (fun l ↦ rpsGame.graph.Adj 1 l) = {0} := by
  ext l
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, rpsGame_graph, SimpleGraph.top_adj, ne_eq]
  constructor
  · intro h; fin_cases l
    · rfl
    · exact absurd rfl h
  · intro h; rw [h]; decide

/-- `rpsGame` is a zero-sum polymatrix game (`IsZeroSum` and `IsWeightedZeroSum` with unit
weights). -/
theorem isZeroSum_rpsGame : rpsGame.IsZeroSum := by
  classical
  rw [rpsGame.isZeroSum_iff]
  intro x _
  rw [Fin.sum_univ_two, rpsGame.mixedPayoff_def, rpsGame.mixedPayoff_def]
  rw [rpsGame_filter_zero, rpsGame_filter_one, Finset.sum_singleton, Finset.sum_singleton]
  simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_rpsMatrix_transpose, dotProduct, mulVec, Fin.sum_univ_three]
  simp only [rpsMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

/-- `rpsGame` is weighted zero-sum with weights `fun _ ↦ 1`. -/
theorem isWeightedZeroSum_rpsGame : IsWeightedZeroSum rpsGame (fun _ ↦ 1) := by
  rw [isWeightedZeroSum_iff]
  refine ⟨fun _ ↦ zero_lt_one, fun x hx ↦ ?_⟩
  simp only [one_mul]
  exact (PolymatrixGame.isZeroSum_iff.mp isZeroSum_rpsGame) x (mem_mixedProfiles_iff.mp hx)

private lemma rpsMatrix_mulVec_eq_zero_iff {v : Fin 3 → ℝ} (hv : IsProbDist v) :
    (∀ i : Fin 3, (rpsMatrix *ᵥ v) i ≤ 0) ↔ ∀ i : Fin 3, v i = 1 / 3 := by
  have hsum : v 0 + v 1 + v 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hv.sum_eq_one
  have expand : ∀ i : Fin 3, (rpsMatrix *ᵥ v) i =
      if i = 0 then -v 1 + v 2 else if i = 1 then v 0 - v 2 else -v 0 + v 1 := by
    intro i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_three, rpsMatrix]
    · simp [mulVec, dotProduct, Fin.sum_univ_three, rpsMatrix]; ring
    · simp [mulVec, dotProduct, Fin.sum_univ_three, rpsMatrix]
  simp_rw [expand]
  constructor
  · intro h
    have h0 : -v 1 + v 2 ≤ 0 := by simpa using h 0
    have h1 : v 0 - v 2 ≤ 0 := by simpa using h 1
    have h2 : -v 0 + v 1 ≤ 0 := by simpa using h 2
    intro i
    fin_cases i
    · change v 0 = 1 / 3; linarith
    · change v 1 = 1 / 3; linarith
    · change v 2 = 1 / 3; linarith
  · intro h i
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    fin_cases i
    · simp [h1, h2]
    · simp [h0, h2]
    · simp [h0, h1]

/-- Unique mixed Nash equilibrium of `rpsGame` is `rpsUniformProfile` (`appendix_v2.tex:372`). -/
theorem isMixedNash_rpsGame_iff {p : ∀ _ : Fin 2, Fin 3 → ℝ} :
    rpsGame.IsMixedNash p ↔ p = rpsUniformProfile := by
  classical
  rw [rpsGame.isMixedNash_iff_pure]
  have h0 : Finset.univ.filter (fun l ↦ rpsGame.graph.Adj 0 l) = {1} := rpsGame_filter_zero
  have h1 : Finset.univ.filter (fun l ↦ rpsGame.graph.Adj 1 l) = {0} := rpsGame_filter_one
  constructor
  · rintro ⟨hp, hbr⟩
    have hzs := (PolymatrixGame.isZeroSum_iff.mp isZeroSum_rpsGame) p hp
    rw [Fin.sum_univ_two, rpsGame.mixedPayoff_def, rpsGame.mixedPayoff_def, h0, h1,
      Finset.sum_singleton, Finset.sum_singleton] at hzs
    simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_rpsMatrix_transpose] at hzs
    have hu0 : rpsGame.mixedPayoff 0 p = p 0 ⬝ᵥ (rpsMatrix *ᵥ p 1) := by
      rw [rpsGame.mixedPayoff_def, h0, Finset.sum_singleton]
      simp [rpsGame]
    have hu1 : rpsGame.mixedPayoff 1 p = p 1 ⬝ᵥ (rpsMatrix *ᵥ p 0) := by
      rw [rpsGame.mixedPayoff_def, h1, Finset.sum_singleton]
      simp [rpsGame, neg_rpsMatrix_transpose]
    have hu0_nn : 0 ≤ p 0 ⬝ᵥ (rpsMatrix *ᵥ p 1) := by
      have hsum : (rpsMatrix *ᵥ p 1) 0 + (rpsMatrix *ᵥ p 1) 1 + (rpsMatrix *ᵥ p 1) 2 = 0 := by
        simp only [mulVec, dotProduct, Fin.sum_univ_three, rpsMatrix, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons]
        ring
      have hi0 := hbr 0 0; have hi1 := hbr 0 1; have hi2 := hbr 0 2
      rw [hu0, rpsGame.pureActionReward_def, h0, Finset.sum_singleton] at hi0 hi1 hi2
      simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hi1 hi2
      linarith
    have hu1_nn : 0 ≤ p 1 ⬝ᵥ (rpsMatrix *ᵥ p 0) := by
      have hsum : (rpsMatrix *ᵥ p 0) 0 + (rpsMatrix *ᵥ p 0) 1 + (rpsMatrix *ᵥ p 0) 2 = 0 := by
        simp only [mulVec, dotProduct, Fin.sum_univ_three, rpsMatrix, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons]
        ring
      have hi0 := hbr 1 0; have hi1 := hbr 1 1; have hi2 := hbr 1 2
      rw [hu1, rpsGame.pureActionReward_def, h1, Finset.sum_singleton] at hi0 hi1 hi2
      simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_rpsMatrix_transpose] at hi0 hi1 hi2
      linarith
    have hu0_eq : p 0 ⬝ᵥ (rpsMatrix *ᵥ p 1) = 0 := by linarith
    have hu1_eq : p 1 ⬝ᵥ (rpsMatrix *ᵥ p 0) = 0 := by linarith
    have hp1_unif : ∀ i, p 1 i = 1 / 3 := (rpsMatrix_mulVec_eq_zero_iff (hp 1)).mp fun i ↦ by
      have hi := hbr 0 i
      rw [hu0, hu0_eq, rpsGame.pureActionReward_def, h0, Finset.sum_singleton] at hi
      simpa [rpsGame] using hi
    have hp0_unif : ∀ i, p 0 i = 1 / 3 := (rpsMatrix_mulVec_eq_zero_iff (hp 0)).mp fun i ↦ by
      have hi := hbr 1 i
      rw [hu1, hu1_eq, rpsGame.pureActionReward_def, h1, Finset.sum_singleton] at hi
      simpa [rpsGame, neg_rpsMatrix_transpose] using hi
    ext k i
    fin_cases k
    · exact hp0_unif i
    · exact hp1_unif i
  · rintro rfl
    have hunif : IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
      rw [isProbDist_iff]
      exact ⟨fun _ ↦ by norm_num, by simp⟩
    refine ⟨fun _ ↦ hunif, fun k i ↦ ?_⟩
    fin_cases k
    · change rpsGame.pureActionReward 0 rpsUniformProfile i ≤
          rpsGame.mixedPayoff 0 rpsUniformProfile
      rw [rpsGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct, Fin.sum_univ_three]
      have hrew : ∀ j : Fin 3, rpsGame.pureActionReward 0 rpsUniformProfile j = 0 := fun j ↦ by
        rw [rpsGame.pureActionReward_def, h0, Finset.sum_singleton]
        simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one, mulVec, dotProduct,
          Fin.sum_univ_three, rpsUniformProfile, rpsMatrix, Matrix.of_apply]
        fin_cases j <;> simp
      simp [hrew]
    · change rpsGame.pureActionReward 1 rpsUniformProfile i ≤
          rpsGame.mixedPayoff 1 rpsUniformProfile
      rw [rpsGame.mixedPayoff_eq_dotProduct_pureActionReward, dotProduct, Fin.sum_univ_three]
      have hrew : ∀ j : Fin 3, rpsGame.pureActionReward 1 rpsUniformProfile j = 0 := fun j ↦ by
        rw [rpsGame.pureActionReward_def, h1, Finset.sum_singleton]
        simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one, mulVec, dotProduct,
          Fin.sum_univ_three, rpsUniformProfile, rpsMatrix]
        fin_cases j <;> simp
      simp [hrew]

/-- For any positive exploration rates `T₁, T₂ > 0`, `rpsUniformProfile` is the unique QRE of
`rpsGame` (`appendix_v2.tex:372`). -/
theorem isQRE_rpsGame_iff {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {p : ∀ _ : Fin 2, Fin 3 → ℝ} :
    IsQRE rpsGame ![T₁, T₂] p ↔ p = rpsUniformProfile := by
  classical
  have hT : ∀ k : Fin 2, 0 < (![T₁, T₂] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> simp [hT₁, hT₂]
  have h0 : Finset.univ.filter (fun l ↦ rpsGame.graph.Adj 0 l) = {1} := rpsGame_filter_zero
  have h1 : Finset.univ.filter (fun l ↦ rpsGame.graph.Adj 1 l) = {0} := rpsGame_filter_one
  have hunif_qre : IsQRE rpsGame ![T₁, T₂] rpsUniformProfile := by
    rw [isQRE_iff]
    refine ⟨mem_profileInterior_iff.mpr fun _ ↦ isInteriorProbDist_iff.mpr
      ⟨isProbDist_iff.mpr ⟨fun _ ↦ by dsimp [rpsUniformProfile]; norm_num,
        by simp [rpsUniformProfile]⟩,
        fun _ ↦ by dsimp [rpsUniformProfile]; norm_num⟩, fun k i ↦ ?_⟩
    fin_cases k
    · change rpsGame.pureActionReward 0 rpsUniformProfile i =
          rpsUniformProfile 0 ⬝ᵥ rpsGame.pureActionReward 0 rpsUniformProfile +
            ![T₁, T₂] 0 * (Real.log (rpsUniformProfile 0 i) -
              ∑ j, rpsUniformProfile 0 j * Real.log (rpsUniformProfile 0 j))
      have hrew : ∀ j : Fin 3, rpsGame.pureActionReward 0 rpsUniformProfile j = 0 := fun j ↦ by
        rw [rpsGame.pureActionReward_def, h0, Finset.sum_singleton]
        simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one, mulVec, dotProduct,
          Fin.sum_univ_three, rpsUniformProfile, rpsMatrix, Matrix.of_apply]
        fin_cases j <;> simp
      simp only [hrew, Fin.sum_univ_three, rpsUniformProfile, dotProduct, mul_zero,
        add_zero, Matrix.cons_val_zero]
      ring
    · change rpsGame.pureActionReward 1 rpsUniformProfile i =
          rpsUniformProfile 1 ⬝ᵥ rpsGame.pureActionReward 1 rpsUniformProfile +
            ![T₁, T₂] 1 * (Real.log (rpsUniformProfile 1 i) -
              ∑ j, rpsUniformProfile 1 j * Real.log (rpsUniformProfile 1 j))
      have hrew : ∀ j : Fin 3, rpsGame.pureActionReward 1 rpsUniformProfile j = 0 := fun j ↦ by
        rw [rpsGame.pureActionReward_def, h1, Finset.sum_singleton]
        simp only [rpsGame, Matrix.cons_val_zero, Matrix.cons_val_one, mulVec, dotProduct,
          Fin.sum_univ_three, rpsUniformProfile, rpsMatrix]
        fin_cases j <;> simp
      simp only [hrew, Fin.sum_univ_three, rpsUniformProfile, dotProduct, mul_zero,
        add_zero, Matrix.cons_val_one]
      ring
  obtain ⟨q, hq, huniq⟩ := existsUnique_isQRE_of_isWeightedZeroSum isWeightedZeroSum_rpsGame hT
  have hq_eq : q = rpsUniformProfile := (huniq rpsUniformProfile hunif_qre).symm
  exact ⟨fun hp ↦ (huniq p hp).trans hq_eq, fun hp ↦ hp ▸ hunif_qre⟩

/-- Payoff matrix $\mathbf{A}$ of player $x$ in Asymmetric Matching Pennies (`experiments.tex:9`).
-/
def ampsA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -2], ![0, 2]]

/-- Corrected payoff matrix $\mathbf{B}_{\mathrm{corr}}$ of player $y$ in Asymmetric Matching
Pennies satisfying $\mathbf{A} + 0.5\,\mathbf{B}_{\mathrm{corr}}^\top = 0$ (`experiments.tex:9`). -/
def ampsBCorrected : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-4, 0], ![4, -4]]

/-- Printed payoff matrix $\mathbf{B}_{\mathrm{printed}}$ in `experiments.tex:9` (containing a
sign reversal in column 0). -/
def ampsBPrinted : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4, 0], ![-4, -4]]

/-- Weighted zero-sum matrix identity $\mathbf{A} + (1/2)\,\mathbf{B}_{\mathrm{corr}}^\top = 0$
for Asymmetric Matching Pennies. -/
theorem ampsA_add_half_transpose_ampsBCorrected :
    ampsA + (1 / 2 : ℝ) • ampsBCorrectedᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ampsA, ampsBCorrected] <;> norm_num

/-- `twoByTwoGame ampsA ampsBCorrected` is weighted zero-sum with weights `(1, 1/2)`, has unique
mixed Nash equilibrium `((1/3, 2/3), (2/3, 1/3))`, and converges to `(0, (1 + exp(-2/5))⁻¹)` at
$T_x = 0, T_y = 10$ (matching Figure 2, panel 4, `experiments.tex:31-36`). -/
theorem ampsCorrected_properties :
    IsWeightedZeroSum (twoByTwoGame ampsA ampsBCorrected) ![1, 1 / 2] ∧
    (∀ p, (twoByTwoGame ampsA ampsBCorrected).IsMixedNash p ↔ p = binProfile (1 / 3) (2 / 3)) ∧
    HasInteriorNash2x2 ampsA ampsBCorrected ∧
    2 * a1Param ampsA < a2Param ampsA ∧
    critTempLower ampsA ampsBCorrected = 4 / Real.log 2 ∧
    ∀ z, IsTwoByTwoTrajectory ampsA ampsBCorrected 10 z →
      Tendsto z atTop (nhds (0, (1 + Real.exp (-2 / 5))⁻¹)) := by
  classical
  have hAB : HasInteriorNash2x2 ampsA ampsBCorrected := by
    rw [hasInteriorNash2x2_iff]
    simp only [ampsA, ampsBCorrected, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have ha1 : a1Param ampsA = -4 := by simp [a1Param_def, ampsA]; norm_num
  have ha2 : a2Param ampsA = -6 := by simp [a2Param_def, ampsA]; norm_num
  have hb1 : b1Param ampsBCorrected = 4 := by simp [b1Param_def, ampsBCorrected]
  have hb2 : b2Param ampsBCorrected = 12 := by simp [b2Param_def, ampsBCorrected]; norm_num
  have h2a : 2 * a1Param ampsA < a2Param ampsA := by linarith
  have hcrit : critTempLower ampsA ampsBCorrected = 4 / Real.log 2 := by
    rw [critTempLower_def, ha1, ha2, hb1]
    have hrat : (-6 : ℝ) / -4 - 1 = (2 : ℝ)⁻¹ := by norm_num
    rw [hrat, Real.log_inv]
    ring
  have hzs : IsWeightedZeroSum (twoByTwoGame ampsA ampsBCorrected) ![1, 1 / 2] := by
    rw [isWeightedZeroSum_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun x _ ↦ ?_⟩
    rw [Fin.sum_univ_two, PolymatrixGame.mixedPayoff_def, PolymatrixGame.mixedPayoff_def]
    have h0 : Finset.univ.filter (fun l ↦ (twoByTwoGame ampsA ampsBCorrected).graph.Adj 0 l) =
        {1} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [twoByTwoGame_graph, Fin.isValue, SimpleGraph.top_adj, ne_eq, Finset.mem_univ,
        true_and]
      constructor
      · intro h; fin_cases l
        · exact absurd rfl h
        · rfl
      · intro h; rw [h]; decide
    have h1 : Finset.univ.filter (fun l ↦ (twoByTwoGame ampsA ampsBCorrected).graph.Adj 1 l) =
        {0} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [twoByTwoGame_graph, Fin.isValue, SimpleGraph.top_adj, ne_eq, Finset.mem_univ,
        true_and]
      constructor
      · intro h; fin_cases l
        · rfl
        · exact absurd rfl h
      · intro h; rw [h]; decide
    rw [h0, h1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      twoByTwoGame_payoffMatrix_zero_one, twoByTwoGame_payoffMatrix_one_zero, dotProduct, mulVec,
      Fin.sum_univ_two, ampsA, ampsBCorrected, Matrix.of_apply]
    ring
  have hnash : ∀ p, (twoByTwoGame ampsA ampsBCorrected).IsMixedNash p ↔
      p = binProfile (1 / 3) (2 / 3) := by
    intro p
    rw [isMixedNash_twoByTwoGame_iff hAB, ha1, ha2, hb1, hb2]
    norm_num
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      have hexp1 : Real.exp 1 < 4 := by
        have h := Real.exp_bound (x := (1 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
          Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, zero_add] at h
        have hab : Real.exp 1 - (1 / 1 + 1 / 1 : ℝ) ≤ |Real.exp 1 - (1 / 1 + 1 / 1)| :=
          le_abs_self _
        have h' : |Real.exp 1 - (1 / 1 + 1 / 1 : ℝ)| ≤ 1 ^ 2 * ((3 : ℝ) / (2 * 2)) := by
          simpa using h
        linarith
      calc
        Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp (2 * (1 / 2 : ℝ)) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp 1 := by norm_num
        _ < 2 ^ 2 := by linarith
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp_lt
  have h10_gt : critTempLower ampsA ampsBCorrected < 10 := by
    rw [hcrit, div_lt_iff₀ (Real.log_pos one_lt_two)]
    linarith
  refine ⟨hzs, hnash, hAB, h2a, hcrit, fun z hz ↦ ?_⟩
  have hlim := tendsto_lowerBoundary_of_critTempLower_lt hAB h2a h10_gt hz
  simpa only [hb1, show (-4 : ℝ) / 10 = -2 / 5 by norm_num] using hlim

/-! ### 3. Logit-plane Lyapunov visualization (`appendix_v2.tex:450-497`, Algorithm 1) -/

/-- Logit transformation $\mathrm{logit}(u) = \ln(u / (1 - u))$ (`appendix_v2.tex:452, 469`). -/
noncomputable def logit (u : ℝ) : ℝ :=
  Real.log (u / (1 - u))

theorem logit_half : logit (1 / 2) = 0 := by
  simp only [logit]
  norm_num

@[simp]
theorem logit_inv_two : logit (2⁻¹ : ℝ) = 0 := by
  simp only [logit]
  norm_num

/-- 2D logit-plane slice of the joint KL Lyapunov potential (`appendix_v2.tex:472-482`,
Algorithm 1), using Mathlib's `Real.sigmoid` and `ProbabilityTheory.binaryPrior`. -/
noncomputable def logitSlicePotential {n : ℕ} (q u_tilde v_tilde : Fin n → ℝ) (α β : ℝ) : ℝ :=
  ∑ k : Fin n, discreteKLDiv (binaryPrior (q k))
    (binaryPrior (Real.sigmoid (α * u_tilde k + β * v_tilde k)))

/-- Explicit binary KL formula evaluated in Algorithm 1 line 18 (`appendix_v2.tex:481`). -/
theorem logitSlicePotential_eq_sum_log {n : ℕ} (q : Fin n → ℝ)
    (u_tilde v_tilde : Fin n → ℝ) (α β : ℝ) :
    logitSlicePotential q u_tilde v_tilde α β =
      ∑ k : Fin n,
        (q k * Real.log (q k / Real.sigmoid (α * u_tilde k + β * v_tilde k)) +
          (1 - q k) *
            Real.log ((1 - q k) / (1 - Real.sigmoid (α * u_tilde k + β * v_tilde k)))) := by
  simp only [logitSlicePotential, discreteKLDiv_eq_sum, Fin.sum_univ_two, binaryPrior_zero,
    binaryPrior_one]

/-- Nonnegativity of `logitSlicePotential` for `q k ∈ (0, 1)`. -/
theorem logitSlicePotential_nonneg {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, q k ∈ Ioo (0 : ℝ) 1)
    (u_tilde v_tilde : Fin n → ℝ) (α β : ℝ) :
    0 ≤ logitSlicePotential q u_tilde v_tilde α β := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hpk := isProbDist_binaryPrior (hq k).1.le (hq k).2.le
  have hzk := isInteriorProbDist_binaryPrior_iff.mpr
    ⟨Real.sigmoid_pos (α * u_tilde k + β * v_tilde k),
      Real.sigmoid_lt_one (α * u_tilde k + β * v_tilde k)⟩
  exact discreteKLDiv_nonneg hpk.nonneg hzk.isProbDist.nonneg hpk.sum_eq_one
    hzk.isProbDist.sum_eq_one fun i hi ↦ (hzk.ne_zero i hi).elim

/-- Vanishing characterization of `logitSlicePotential`: `logitSlicePotential = 0` iff the affine
logit slice hits `logit (q k)` at every coordinate `k`. -/
theorem logitSlicePotential_eq_zero_iff {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, q k ∈ Ioo (0 : ℝ) 1)
    (u_tilde v_tilde : Fin n → ℝ) (α β : ℝ) :
    logitSlicePotential q u_tilde v_tilde α β = 0 ↔
      ∀ k : Fin n, α * u_tilde k + β * v_tilde k = logit (q k) := by
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ discreteKLDiv (binaryPrior (q k))
        (binaryPrior (Real.sigmoid (α * u_tilde k + β * v_tilde k))) := by
    intro k _
    have hpk := isProbDist_binaryPrior (hq k).1.le (hq k).2.le
    have hzk := isInteriorProbDist_binaryPrior_iff.mpr
      ⟨Real.sigmoid_pos (α * u_tilde k + β * v_tilde k),
        Real.sigmoid_lt_one (α * u_tilde k + β * v_tilde k)⟩
    exact discreteKLDiv_nonneg hpk.nonneg hzk.isProbDist.nonneg hpk.sum_eq_one
      hzk.isProbDist.sum_eq_one fun i hi ↦ (hzk.ne_zero i hi).elim
  rw [logitSlicePotential, Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk0 := h k (Finset.mem_univ k)
    by_contra hne
    have hdist_ne : binaryPrior (q k) ≠
        binaryPrior (Real.sigmoid (α * u_tilde k + β * v_tilde k)) := by
      intro heq
      have h0 := congrFun heq 0
      simp only [binaryPrior_zero] at h0
      apply hne
      rw [logit, h0, Real.log_sigmoid_div_one_sub]
    have hpos := discreteKLDiv_pos_of_ne
      (isProbDist_binaryPrior (hq k).1.le (hq k).2.le)
      (isInteriorProbDist_binaryPrior_iff.mpr
        ⟨Real.sigmoid_pos (α * u_tilde k + β * v_tilde k),
          Real.sigmoid_lt_one (α * u_tilde k + β * v_tilde k)⟩)
      hdist_ne
    linarith
  · rw [h k, logit, Real.sigmoid_log_div_one_sub (hq k).1 (hq k).2, discreteKLDiv_self]

private lemma discreteKLDiv_binaryPrior_sigmoid_eq (q₀ z : ℝ) (hq : q₀ ∈ Ioo (0 : ℝ) 1) :
    discreteKLDiv (binaryPrior q₀) (binaryPrior (Real.sigmoid z)) =
      q₀ * Real.log q₀ + (1 - q₀) * Real.log (1 - q₀) + (Real.log (1 + Real.exp z) - q₀ * z) := by
  have he := Real.exp_pos z
  have h1e : 0 < 1 + Real.exp z := by linarith
  have h1s : 1 - Real.sigmoid z = (1 + Real.exp z)⁻¹ := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
  have hsig : Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [he.ne', h1e.ne']
    ring
  rw [discreteKLDiv_eq_sum, Fin.sum_univ_two]
  simp only [binaryPrior_zero, binaryPrior_one, h1s]
  rw [Real.log_div hq.1.ne' (Real.sigmoid_pos z).ne',
    Real.log_div (sub_pos.mpr hq.2).ne' (inv_pos.mpr h1e).ne',
    hsig, Real.log_div he.ne' h1e.ne', Real.log_exp, Real.log_inv]
  ring

private lemma convexOn_log_one_add_exp_sub (q₀ : ℝ) :
    ConvexOn ℝ univ (fun z : ℝ ↦ Real.log (1 + Real.exp z) - q₀ * z) := by
  let f : ℝ → ℝ := fun z ↦ Real.log (1 + Real.exp z) - q₀ * z
  let f' : ℝ → ℝ := fun z ↦ Real.sigmoid z - q₀
  let f'' : ℝ → ℝ := fun z ↦ Real.sigmoid z * (1 - Real.sigmoid z)
  have hf1 : ∀ z, HasDerivAt f (f' z) z := fun z ↦
    ((Real.hasDerivAt_log_one_add_exp z).sub ((hasDerivAt_id z).const_mul q₀)).congr_deriv
      (by dsimp [f']; ring)
  have hf_eq : deriv f = f' := funext fun z ↦ (hf1 z).deriv
  have hf2 : ∀ z, HasDerivAt f' (f'' z) z := fun z ↦
    (Real.hasDerivAt_sigmoid z).sub_const q₀
  have hf2_eq : deriv (deriv f) = f'' := by
    rw [hf_eq]
    exact funext fun z ↦ (hf2 z).deriv
  exact convexOn_of_deriv2_nonneg convex_univ
    (fun z _ ↦ (hf1 z).continuousAt.continuousWithinAt)
    (fun z _ ↦ (hf1 z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦ by rw [hf_eq]; exact (hf2 z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦ by
      change 0 ≤ deriv (deriv f) z
      rw [hf2_eq]
      exact mul_nonneg (Real.sigmoid_pos z).le (sub_pos.mpr (Real.sigmoid_lt_one z)).le)

/-- Convexity of the 2D logit-plane KL Lyapunov slice (`experiments.tex:81`,
`appendix_v2.tex:495`, Algorithm 1). -/
theorem convexOn_logitSlicePotential {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, q k ∈ Ioo (0 : ℝ) 1)
    (u_tilde v_tilde : Fin n → ℝ) :
    ConvexOn ℝ univ (fun p : ℝ × ℝ ↦ logitSlicePotential q u_tilde v_tilde p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ logitSlicePotential q u_tilde v_tilde p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ k : Fin n,
        (q k * Real.log (q k) + (1 - q k) * Real.log (1 - q k) +
          (Real.log (1 + Real.exp (p.1 * u_tilde k + p.2 * v_tilde k)) -
            q k * (p.1 * u_tilde k + p.2 * v_tilde k))) := by
    ext ⟨α, β⟩
    simp only [logitSlicePotential]
    exact Finset.sum_congr rfl fun k _ ↦ discreteKLDiv_binaryPrior_sigmoid_eq (q k) _ (hq k)
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact convexOn_const _ convex_univ
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    refine ConvexOn.add ?_ ih
    refine (convexOn_const _ convex_univ).add ?_
    let L : ℝ × ℝ →ₗ[ℝ] ℝ :=
      (u_tilde k • LinearMap.fst ℝ ℝ ℝ) + (v_tilde k • LinearMap.snd ℝ ℝ ℝ)
    have hcomp := (convexOn_log_one_add_exp_sub (q k)).comp_linearMap L
    refine hcomp.congr fun p _ ↦ ?_
    dsimp only [Function.comp_def, L]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, mul_comm (u_tilde k), mul_comm (v_tilde k)]

/-! ### 4. Compiling counterexamples for source discrepancies (`arXiv:2106.12928v1`) -/

/-- **Erratum 1 counterexample (`appendix_v2.tex:428`, Proposition C.1)**: with
$A = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ and
$B = \begin{pmatrix} 2 & 1 \\ 5 & 0 \end{pmatrix}$, `HasInteriorNash2x2 A B`
holds and the literal inequality $a_2 > 2 a_1$ (`2 * a1Param A < a2Param A`) holds, yet
`critTempUpper A B < 0` and at $T_y = 1/2 > \mathrm{critTempUpper}\;A\;B$, an interior resting
point exists and attracts all interior trajectories (refuting Proposition C.1 item 3 under the
printed inequality). -/
theorem counterexample_prop_2by2_literal_inequality :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![5, 0]]
    HasInteriorNash2x2 A B ∧
    2 * a1Param A < a2Param A ∧
    critTempUpper A B < 0 ∧
    (∃ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      critTempUpper A B < (1 / 2 : ℝ) ∧ twoByTwoField A B (1 / 2) z = (0, 0) ∧
        ∀ traj, IsTwoByTwoTrajectory A B (1 / 2) traj → Tendsto traj atTop (nhds z)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![5, 0]]
  have hAB : HasInteriorNash2x2 A B := by
    rw [hasInteriorNash2x2_iff]
    simp only [A, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have ha1 : a1Param A = -2 := by simp [a1Param_def, A]
  have ha2 : a2Param A = -3 := by simp [a2Param_def, A]; norm_num
  have hb1 : b1Param B = 1 := by simp [b1Param_def, B]
  have hb2 : b2Param B = 4 := by simp [b2Param_def, B]; norm_num
  have hlit : 2 * a1Param A < a2Param A := by linarith
  have hcrit : critTempUpper A B < 0 := critTempUpper_neg_of_literal hAB hlit
  have hcrit_lt_half : critTempUpper A B < 1 / 2 := hcrit.trans (by norm_num)
  have hcritL : critTempLower A B = 1 / Real.log 2 := by
    rw [critTempLower_def, ha1, ha2, hb1]
    have hrat : (-3 : ℝ) / -2 - 1 = (2 : ℝ)⁻¹ := by norm_num
    rw [hrat, Real.log_inv]
    ring
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hhalf_lt : (1 / 2 : ℝ) < critTempLower A B := by
    rw [hcritL, lt_div_iff₀ (Real.log_pos one_lt_two)]
    linarith
  let z₀ : ℝ × ℝ :=
    ((b1Param B + (1 / 2 : ℝ) * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
      a1Param A / a2Param A)
  have hz₀_mem : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    have hfp := interiorFixedPoints_eq_singleton_of_lt_critTempLower hAB hlit
      (by norm_num : (0 : ℝ) < 1 / 2) hhalf_lt
    have hmem : z₀ ∈ {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 |
        twoByTwoField A B (1 / 2) z = (0, 0)} := by
      rw [hfp]; rfl
    exact hmem.1
  have hz₀_zero : twoByTwoField A B (1 / 2) z₀ = (0, 0) :=
    (twoByTwoField_eq_zero_iff_of_mem_Ioo hAB (1 / 2) hz₀_mem).mpr ⟨rfl, rfl⟩
  exact ⟨hAB, hlit, hcrit, z₀, hz₀_mem, hcrit_lt_half, hz₀_zero,
    fun traj htraj ↦ tendsto_interiorRest_of_lt_critTempLower hAB hlit (by norm_num) hhalf_lt htraj⟩

/-- **Erratum 2 counterexample (`experiments.tex:9`)**: with the printed matrix
$\mathbf{B}_{\mathrm{printed}} = \begin{pmatrix} 4 & 0 \\ -4 & -4 \end{pmatrix}$,
$\mathbf{A} + 0.5\,\mathbf{B}_{\mathrm{printed}}^\top \neq 0$, `twoByTwoGame ampsA ampsBPrinted`
is not weighted zero-sum for any positive weights `w`, and `((1/3, 2/3), (2/3, 1/3))` is not a
Nash equilibrium. -/
theorem counterexample_amps_printed_matrices :
    ampsA + (1 / 2 : ℝ) • ampsBPrintedᵀ ≠ 0 ∧
    (¬ ∃ w : Fin 2 → ℝ, IsWeightedZeroSum (twoByTwoGame ampsA ampsBPrinted) w) ∧
    ¬ (twoByTwoGame ampsA ampsBPrinted).IsMixedNash (binProfile (1 / 3) (2 / 3)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [ampsA, ampsBPrinted] at h00
    norm_num at h00
  · rintro ⟨w, hzw⟩
    rw [isWeightedZeroSum_iff] at hzw
    rcases hzw with ⟨hw, hzero⟩
    let s : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ↦ Pi.single 0 1
    have hs : s ∈ mixedProfiles (fun _ : Fin 2 ↦ Fin 2) :=
      mem_mixedProfiles_iff.mpr fun _ ↦ isProbDist_pi_single 0
    have hsum := hzero s hs
    rw [Fin.sum_univ_two, PolymatrixGame.mixedPayoff_pi_single,
      PolymatrixGame.mixedPayoff_pi_single] at hsum
    have h0 : Finset.univ.filter (fun l ↦ (twoByTwoGame ampsA ampsBPrinted).graph.Adj 0 l) =
        {1} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [twoByTwoGame_graph, Fin.isValue, SimpleGraph.top_adj, ne_eq, Finset.mem_univ,
        true_and]
      constructor
      · intro h; fin_cases l
        · exact absurd rfl h
        · rfl
      · intro h; rw [h]; decide
    have h1 : Finset.univ.filter (fun l ↦ (twoByTwoGame ampsA ampsBPrinted).graph.Adj 1 l) =
        {0} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [twoByTwoGame_graph, Fin.isValue, SimpleGraph.top_adj, ne_eq, Finset.mem_univ,
        true_and]
      constructor
      · intro h; fin_cases l
        · rfl
        · exact absurd rfl h
      · intro h; rw [h]; decide
    rw [PolymatrixGame.purePayoff_def, h0, Finset.sum_singleton,
      PolymatrixGame.purePayoff_def, h1, Finset.sum_singleton] at hsum
    simp only [twoByTwoGame_payoffMatrix_zero_one, twoByTwoGame_payoffMatrix_one_zero,
      ampsA, ampsBPrinted, Matrix.of_apply, Matrix.cons_val_zero] at hsum
    linarith [hw 0, hw 1]
  · intro hnash
    rw [PolymatrixGame.isMixedNash_iff_pure] at hnash
    have hbr := hnash.2 1 0
    rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward] at hbr
    simp only [pureActionReward_twoByTwoGame_one, binProfile_zero, binProfile_one, dotProduct,
      mulVec, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one, ampsBPrinted, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hbr
    linarith

/-- **Erratum 3 counterexample (`appendix_v2.tex:40-49`, Proposition A.1)**: without the time
rescaling $t \mapsto (\alpha / T) t$, at $\alpha = 1/2, T = 1$, $r \equiv 0$, $Q_0(t) = e^{-t/2},
Q_1(t) = 0$, the Boltzmann choice trajectory satisfies $\dot{Q}_i(t) = \alpha(r_i(t) - Q_i(t))$
for all $t$, yet at every strictly positive time $t > 0$ (matching `\eqref{eq:boltzmann}`'s
$t > 0$ domain) its derivative differs from the unrescaled ODE `\eqref{eq:qlear}`. -/
theorem counterexample_prop_main_unrescaled :
    let Q : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t / 2), 0]
    let r : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let x : ℝ → Fin 2 → ℝ := fun t ↦ gibbsWeight 1 (Q t)
    (∀ t : ℝ, ∀ j : Fin 2, HasDerivAt (fun s ↦ Q s j) ((1 / 2 : ℝ) * (r t j - Q t j)) t) ∧
    ∀ t : ℝ, 0 < t → ∃ d : ℝ, HasDerivAt (fun s ↦ x s 0) d t ∧
      d ≠ x t 0 * (r t 0 - ∑ j : Fin 2, r t j * x t j -
        1 * (Real.log (x t 0) - ∑ j : Fin 2, x t j * Real.log (x t j))) := by
  dsimp only
  let Q : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t / 2), 0]
  let r : ℝ → Fin 2 → ℝ := fun _ ↦ 0
  let x : ℝ → Fin 2 → ℝ := fun t ↦ gibbsWeight 1 (Q t)
  have hQ : ∀ t : ℝ, ∀ j : Fin 2,
      HasDerivAt (fun s ↦ Q s j) ((1 / 2 : ℝ) * (r t j - Q t j)) t := by
    intro t j
    fin_cases j
    · have hd := ((hasDerivAt_id t).neg.div_const 2).exp
      refine hd.congr_deriv ?_
      simp [Q, r]
      ring
    · simpa [Q, r] using hasDerivAt_const t (0 : ℝ)
  refine ⟨hQ, fun t _ ↦ ?_⟩
  have hd_unresc := hasDerivAt_boltzmann_qlearning_unrescaled (T := 1) one_ne_zero (1 / 2)
    (Q := Q) (r := r) (t := t) (hQ t) 0
  refine ⟨_, hd_unresc, ?_⟩
  let a : ℝ := Real.exp (-t / 2)
  have ha_pos : 0 < a := Real.exp_pos (-t / 2)
  have hx0_pos : 0 < x t 0 := gibbsWeight_pos 1 (Q t) 0
  have hx1_pos : 0 < x t 1 := gibbsWeight_pos 1 (Q t) 1
  have hxt_sum : x t 0 + x t 1 = 1 := by
    have hs := sum_gibbsWeight 1 (Q t)
    rw [Fin.sum_univ_two] at hs
    exact hs
  have h0_eq : x t 0 = Real.exp a / (Real.exp a + 1) := by
    simp [x, gibbsWeight_def, Q, a, Fin.sum_univ_two]
  have h1_eq : x t 1 = 1 / (Real.exp a + 1) := by
    simp [x, gibbsWeight_def, Q, a, Fin.sum_univ_two]
  have hlog_diff : Real.log (x t 0) - Real.log (x t 1) = a := by
    have he := Real.exp_pos a
    have h1e : 0 < Real.exp a + 1 := by linarith
    rw [h0_eq, h1_eq, Real.log_div he.ne' h1e.ne', Real.log_div one_ne_zero h1e.ne',
      Real.log_exp, Real.log_one]
    ring
  have hbrack_ne : r t 0 - ∑ j : Fin 2, r t j * x t j -
      1 * (Real.log (x t 0) - ∑ j : Fin 2, x t j * Real.log (x t j)) ≠ 0 := by
    simp only [r, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, one_mul,
      Fin.sum_univ_two]
    have hval : -(Real.log (x t 0) - (x t 0 * Real.log (x t 0) + x t 1 * Real.log (x t 1))) =
        -(x t 1 * a) := by
      have hid : -(Real.log (x t 0) - (x t 0 * Real.log (x t 0) + x t 1 * Real.log (x t 1))) =
          (x t 0 + x t 1 - 1) * Real.log (x t 0) -
            x t 1 * (Real.log (x t 0) - Real.log (x t 1)) := by
        ring
      rw [hid, hxt_sum, hlog_diff]
      ring
    linarith [mul_pos hx1_pos ha_pos]
  intro heq
  have heq' : (1 / 2 / 1 : ℝ) * x t 0 * (r t 0 - ∑ j : Fin 2, r t j * x t j -
      1 * (Real.log (x t 0) - ∑ j : Fin 2, x t j * Real.log (x t j))) =
      x t 0 * (r t 0 - ∑ j : Fin 2, r t j * x t j -
        1 * (Real.log (x t 0) - ∑ j : Fin 2, x t j * Real.log (x t j))) := by
    simpa only [r, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero] using heq
  have hmul : ((1 / 2 / 1 : ℝ) - 1) * (x t 0 * (r t 0 - ∑ j : Fin 2, r t j * x t j -
      1 * (Real.log (x t 0) - ∑ j : Fin 2, x t j * Real.log (x t j)))) = 0 := by
    linear_combination heq'
  rcases mul_eq_zero.mp hmul with h1 | h2
  · norm_num at h1
  · rcases mul_eq_zero.mp h2 with h2a | h2b
    · exact hx0_pos.ne' h2a
    · exact hbrack_ne h2b

/-- **Erratum 4 counterexample (`appendix_v2.tex:474`, Algorithm 1 line 12)**: the printed
parenthesization $\exp(z / (z + 1))$ leaves $(0, 1)$ at $z = 1$ ($\exp(1/2) > 1$), whereas the
intended logistic sigmoid `Real.sigmoid z = (1 + exp (-z))⁻¹ = exp z / (exp z + 1)` lies in
$(0, 1)$. -/
theorem counterexample_alg_visual_parentheses :
    (1 : ℝ) < Real.exp ((1 : ℝ) / (1 + 1)) ∧ Real.sigmoid 1 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, Real.sigmoid_pos 1, Real.sigmoid_lt_one 1⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / (1 + 1) := by norm_num
  linarith [Real.add_one_lt_exp hpos.ne']

end Papers.arxiv_2106_12928

end
