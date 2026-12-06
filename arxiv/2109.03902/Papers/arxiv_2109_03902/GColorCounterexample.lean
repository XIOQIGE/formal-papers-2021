module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Taghavi, "Simplified Quantum
   Algorithm for the Oracle Identification Problem", arXiv:2109.03902,
   https://arxiv.org/abs/2109.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Papers.arxiv_2109_03902.QuantumTreeWalk
import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial

/-!
# Zero-Segment Counterexample and Non-Vacuity for Theorem 2

This module formalizes the zero-segment counterexample and non-vacuity analysis for **Theorem 2**
(`OIP-PRA.tex:113-120, 212-215`) of Leila Taghavi,
*Simplified Quantum Algorithm for the Oracle Identification Problem* (`arXiv:2109.03902v1`),
under standard Lean axioms:

* **Counterexample to the unshifted formula (`T_{g, x} = 0`)**: in `OIP-PRA.tex:212-215`, factoring
  `√(T_{g, x})` out of `(√(T_{g, x} + 1) - √(T_{g, x}))⁻¹` divides inside the radical by
  `T_{g, x}`, which fails when a red-terminated segment has `T_{g, x} = 0`. On the depth-`n`
  classical decision list for `OR_n = Cslib.threshold n 1` equipped with the valid G-coloring
  that always guesses `true`, every root-to-leaf path has at most one `.black` edge, so
  `literalGColorCost c x ≤ 1` for all `x ∈ {0, 1}^n`, while the polynomial-method lower bound
  `Cslib.Quantum.card_le_sixteen_mul_sq_of_threshold_one_right` forces `Ω(√n)` quantum queries
  (`not_exists_universal_bound_literalGColorCost`).
* **Joint-hypothesis non-vacuity witness**: we instantiate `thm_binaryClassical2quantumW` on
  `OR_4` (`OIP-PRA.tex:105`, Fig. 2) with the `false`-guessing G-coloring
  (`nonvacuity_thm_binaryClassical2quantumW`).

## Main results

* `Papers.arxiv_2109_03902.not_exists_universal_bound_literalGColorCost`: refutation of a
  universal `O(max_x literalGColorCost c x)` upper bound when `T_{g, x} = 0` is permitted.
* `Papers.arxiv_2109_03902.nonvacuity_thm_binaryClassical2quantumW`: unconditional non-degenerate
  witness instantiating all hypotheses of `thm_binaryClassical2quantumW`.
-/

public section

namespace Papers.arxiv_2109_03902

open Finset

/-- Classical decision list computing `∃ j ≥ k, x_j = true` (`OR` on suffix `[k, n)`). -/
private def orSuffixTree (n : ℕ) : (k : ℕ) → Cslib.DecisionTree (Fin n) Bool
  | k =>
      if hk : k < n then
        .node ⟨k, hk⟩ (orSuffixTree n (k + 1)) (.leaf true)
      else
        .leaf false
termination_by k => n - k

private theorem orSuffixTree_of_not_lt {n k : ℕ} (h : ¬ k < n) :
    orSuffixTree n k = .leaf false := by
  rw [orSuffixTree]
  simp [h]

private theorem orSuffixTree_of_lt {n k : ℕ} (h : k < n) :
    orSuffixTree n k = .node ⟨k, h⟩ (orSuffixTree n (k + 1)) (.leaf true) := by
  rw [orSuffixTree]
  simp [h]

private theorem eval_orSuffixTree (n k : ℕ) (x : Cslib.BitString n) :
    (orSuffixTree n k).eval x = decide (∃ j : Fin n, k ≤ j.val ∧ x j = true) := by
  induction hk_ind : n - k generalizing k with
  | zero =>
    have hnotlt : ¬ k < n := by omega
    rw [orSuffixTree_of_not_lt hnotlt]
    simp only [Cslib.DecisionTree.eval, Bool.false_eq, decide_eq_false_iff_not, not_exists,
      not_and]
    intro j hj
    omega
  | succ m ih =>
    have hlt : k < n := by omega
    rw [orSuffixTree_of_lt hlt]
    simp only [Cslib.DecisionTree.eval]
    cases hx : x ⟨k, hlt⟩
    · rw [Bool.cond_false, ih (k + 1) (by omega), decide_eq_decide]
      constructor
      · rintro ⟨j, hj, hxj⟩
        exact ⟨j, by omega, hxj⟩
      · rintro ⟨j, hj, hxj⟩
        have hjne : j.val ≠ k := by
          intro heq
          have : j = ⟨k, hlt⟩ := Fin.ext heq
          subst this
          simp [hx] at hxj
        exact ⟨j, by omega, hxj⟩
    · rw [Bool.cond_true]
      symm
      rw [decide_eq_true_eq]
      exact ⟨⟨k, hlt⟩, le_rfl, hx⟩

private theorem orSuffixTree_computes_threshold (n : ℕ) :
    ComputesOn (orSuffixTree n 0) Set.univ (Cslib.threshold n 1) := by
  intro x _
  rw [eval_orSuffixTree, Cslib.threshold_apply, decide_eq_decide, Cslib.BitString.weight,
    Nat.succ_le_iff, Finset.card_pos]
  constructor
  · rintro ⟨j, _, hxj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Nat.zero_le _, (Finset.mem_filter.mp hj).2⟩

/-- Valid G-coloring of any tree guessing constant Boolean `g₀` at every internal node. -/
private def constGuessColoring {ι β : Type*} (t : Cslib.DecisionTree ι β) (g₀ : Bool) :
    GColoring t where
  color _ q := if q = g₀ then .black else .red
  existsUnique_black _ := ⟨g₀, by simp, fun q hq ↦ by by_contra hne; simp [hne] at hq⟩

private theorem pathColors_orSuffixTree_guess_true (n : ℕ) :
    ∀ (k : ℕ) (x : Cslib.BitString n),
      ∃ r : ℕ,
        pathColors (constGuessColoring (orSuffixTree n k) true) x = List.replicate r .red ∨
        pathColors (constGuessColoring (orSuffixTree n k) true) x =
          List.replicate r .red ++ [.black] := by
  intro k x
  induction hk_ind : n - k generalizing k with
  | zero =>
    have hnotlt : ¬ k < n := by omega
    rw [orSuffixTree_of_not_lt hnotlt]
    exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
    have hlt : k < n := by omega
    rw [orSuffixTree_of_lt hlt]
    let c' := constGuessColoring
      (Cslib.DecisionTree.node ⟨k, hlt⟩ (orSuffixTree n (k + 1)) (.leaf true)) true
    have hleft : c'.left = constGuessColoring (orSuffixTree n (k + 1)) true := by ext v q; rfl
    have hc_false : c'.color none false = .red := rfl
    have hc_true : c'.color none true = .black := rfl
    change ∃ r, pathColors c' x = List.replicate r .red ∨
      pathColors c' x = List.replicate r .red ++ [.black]
    cases hx : x ⟨k, hlt⟩
    · obtain ⟨r, hr | hr⟩ := ih (k + 1) (by omega)
      · refine ⟨r + 1, Or.inl ?_⟩
        simp [hx, hc_false, hleft, hr, List.replicate_succ]
      · refine ⟨r + 1, Or.inr ?_⟩
        simp [hx, hc_false, hleft, hr, List.replicate_succ]
    · exact ⟨0, Or.inr (by simp [hx, hc_true])⟩

private theorem colorsToBlackRuns_replicate_red :
    ∀ r : ℕ, colorsToBlackRuns (List.replicate r .red) = List.replicate (r + 1) 0
  | 0 => colorsToBlackRuns_nil
  | r + 1 => by
    simp [List.replicate_succ, colorsToBlackRuns_replicate_red r]

private theorem colorsToBlackRuns_replicate_red_append_black :
    ∀ r : ℕ, colorsToBlackRuns (List.replicate r .red ++ [.black]) = List.replicate r 0 ++ [1]
  | 0 => by simp [colorsToBlackRuns_cons_black]
  | r + 1 => by
    simp [List.replicate_succ, colorsToBlackRuns_replicate_red_append_black r]

private theorem literalGColorCost_orSuffixTree_guess_true_le_one (n : ℕ) (x : Cslib.BitString n) :
    literalGColorCost (constGuessColoring (orSuffixTree n 0) true) x ≤ 1 := by
  rw [literalGColorCost_eq_sum_map_blackRuns]
  obtain ⟨r, hr | hr⟩ := pathColors_orSuffixTree_guess_true n 0 x
  · rw [blackRuns_of_pathColors_eq _ _ hr, colorsToBlackRuns_replicate_red]
    simp
  · rw [blackRuns_of_pathColors_eq _ _ hr, colorsToBlackRuns_replicate_red_append_black]
    simp

/-- **Counterexample to the unshifted formula in Theorem 2** (`OIP-PRA.tex:118, 212-215`):
there is no universal constant `C : ℝ` bounding `quantumQueryComplexity Set.univ f` by
`C * B` whenever `literalGColorCost c x ≤ B` for all `x`, because `OR_n` on `orSuffixTree n 0` with
all-`true` guesses has `literalGColorCost ≤ 1` for every `n` while requiring `Ω(√n)` quantum
queries. -/
theorem not_exists_universal_bound_literalGColorCost :
    ¬ ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (f : Cslib.BitString n → Bool)
      (t : Cslib.DecisionTree (Fin n) Bool) (c : GColoring t) (B : ℝ),
      ComputesOn t Set.univ f → 0 ≤ B → (∀ x, literalGColorCost c x ≤ B) →
      (quantumQueryComplexity Set.univ f : ℝ) ≤ C * B := by
  classical
  rintro ⟨C, hC⟩
  let K : ℕ := Nat.ceil (max C 0)
  let N : ℕ := 16 * K ^ 2 + 1
  have hNpos : 0 < N := by positivity
  let f : Cslib.BitString N → Bool := Cslib.threshold N 1
  let t := orSuffixTree N 0
  let c := constGuessColoring t true
  have hub := hC N hNpos f t c 1 (orSuffixTree_computes_threshold N) zero_le_one
    (literalGColorCost_orSuffixTree_guess_true_le_one N)
  rw [mul_one] at hub
  obtain ⟨W, hFW, U, ψ₀, hψ₀, S_out, hdisj, hprob⟩ :=
    (hasBoundedErrorQuantumQueryAlg_iff_fintype hNpos Set.univ f
      (quantumQueryComplexity Set.univ f)).mp
      (hasBoundedErrorQuantumQueryAlg_quantumQueryComplexity Set.univ f)
  let instFW : Fintype (Fin N × Bool × W) :=
    @instFintypeProd _ _ inferInstance (@instFintypeProd _ _ inferInstance hFW)
  set q := quantumQueryComplexity Set.univ f
  have herr : ∀ x : Cslib.BitString N,
      |Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out true) -
        Cslib.BitString.bitVal ℝ (Cslib.threshold N 1 x)| ≤ 1 / 3 := by
    intro x
    have hnorm : ‖Cslib.Quantum.run U ψ₀ x q‖ = 1 :=
      (Cslib.Quantum.norm_run U ψ₀ x q).trans hψ₀
    have hp := hprob x trivial
    have hle1 : Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out true) ≤ 1 := by
      have := @Cslib.Quantum.measureProb_le_measureProb_univ (Fin N × Bool × W) instFW
        (Cslib.Quantum.run U ψ₀ x q) (S_out true)
      rwa [@Cslib.Quantum.measureProb_univ (Fin N × Bool × W) instFW, hnorm, one_pow] at this
    have h0 := Cslib.Quantum.measureProb_nonneg (Cslib.Quantum.run U ψ₀ x q) (S_out true)
    cases hfx : Cslib.threshold N 1 x
    · change 2 / 3 ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q)
        (S_out (Cslib.threshold N 1 x)) at hp
      rw [hfx] at hp
      have hdisj_tf : Disjoint (S_out true) (S_out false) := hdisj (by decide : true ≠ false)
      have hsum_le : Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out true) +
          Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out false) ≤ 1 := by
        have hunion : Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q)
            (S_out true ∪ S_out false) ≤ 1 := by
          have := @Cslib.Quantum.measureProb_le_measureProb_univ (Fin N × Bool × W) instFW
            (Cslib.Quantum.run U ψ₀ x q) (S_out true ∪ S_out false)
          rwa [@Cslib.Quantum.measureProb_univ (Fin N × Bool × W) instFW, hnorm, one_pow] at this
        simpa [Cslib.Quantum.measureProb, Finset.sum_union hdisj_tf] using hunion
      simp only [Cslib.BitString.bitVal_false, sub_zero, abs_le]
      exact ⟨by linarith, by linarith⟩
    · change 2 / 3 ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q)
        (S_out (Cslib.threshold N 1 x)) at hp
      rw [hfx] at hp
      simp only [Cslib.BitString.bitVal_true, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hlb : N ≤ 16 * q ^ 2 :=
    @Cslib.Quantum.card_le_sixteen_mul_sq_of_threshold_one_right N W hFW U ψ₀ hψ₀ q
      (S_out true) herr
  have hqK : (q : ℝ) ≤ K := hub.trans ((le_max_left C 0).trans (Nat.le_ceil _))
  have hqK_nat : q ≤ K := Nat.cast_le.mp hqK
  have hsq_le : 16 * q ^ 2 ≤ 16 * K ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hqK_nat 2)
  omega

/-- Non-degenerate joint-hypothesis non-vacuity witness for `thm_binaryClassical2quantumW` on
`OR_4 = Cslib.threshold 4 1` (`OIP-PRA.tex:105`, Fig. 2) with the `false`-guessing
G-coloring. -/
theorem nonvacuity_thm_binaryClassical2quantumW :
    ∃ (n : ℕ) (t : Cslib.DecisionTree (Fin n) Bool) (c : GColoring t)
      (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → Bool) (B : ℝ),
      1 < n ∧ f (fun _ ↦ false) ≠ f (fun _ ↦ true) ∧
      ComputesOn t D f ∧ 0 < B ∧ (∀ x ∈ D, repairedGColorCost c x ≤ B) ∧
      (quantumQueryComplexity D f : ℝ) ≤ gColorWalkConstant * B := by
  let t := orSuffixTree 4 0
  let c := constGuessColoring t false
  let f := Cslib.threshold 4 1
  have hcost : ∀ x : Cslib.BitString 4, repairedGColorCost c x ≤ 4 := by
    intro x
    have hdepth : t.cost x ≤ 4 := by
      have hgen : ∀ k ≤ 4, (orSuffixTree 4 k).cost x ≤ 4 - k := by
        intro k hk
        induction hk_ind : 4 - k generalizing k with
        | zero =>
          have hnotlt : ¬ k < 4 := by omega
          rw [orSuffixTree_of_not_lt hnotlt, Cslib.DecisionTree.cost_leaf]
        | succ m ih =>
          have hlt : k < 4 := by omega
          rw [orSuffixTree_of_lt hlt, Cslib.DecisionTree.cost_node]
          cases hx : x ⟨k, hlt⟩
          · rw [Bool.cond_false]
            have := ih (k + 1) (by omega) (by omega)
            omega
          · rw [Bool.cond_true, Cslib.DecisionTree.cost_leaf]
            omega
      exact hgen 0 (by omega)
    exact (repairedGColorCost_le_cost c x).trans (by exact_mod_cast hdepth)
  have hnonconst : f (fun _ ↦ false) ≠ f (fun _ ↦ true) := by
    have hf0 : f (fun _ ↦ false) = false := by
      simp [f, Cslib.threshold_apply, Cslib.BitString.weight]
    have hf1 : f (fun _ ↦ true) = true := by
      simp [f, Cslib.threshold_apply, Cslib.BitString.weight]
    rw [hf0, hf1]
    decide
  refine ⟨4, t, c, Set.univ, f, 4, by omega, hnonconst, orSuffixTree_computes_threshold 4,
    by norm_num, fun x _ ↦ hcost x, ?_⟩
  exact thm_binaryClassical2quantumW t c Set.univ f
    (orSuffixTree_computes_threshold 4) (by norm_num) (fun x _ ↦ hcost x)

end Papers.arxiv_2109_03902
