module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.Application
public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock

import Mathlib.Tactic.FinCases

/-!
# Section 5 (Part 2): Topological Conjugacy vs. Inverse Hull Isomorphism

This module formalizes the dynamical and semilattice-separation results of Section 5
(*An application*, lines 597–644) of Beaupré, Dickson, Milan, and Sum,
*On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. **Entropy separation and non-conjugacy of $X_{T_1}$ and $X_{T_2}$ (line 597)**:
   `wordComplexity_oneSidedMarkovShift_appMatrix1`, `coverEntropy_oneSidedMarkovShift_appMatrix1`
   ($h(X_{T_1}) = \log 2$), `le_coverEntropy_oneSidedMarkovShift_appMatrix2`
   ($\log(11/5) \le h(X_{T_2})$), `coverEntropy_oneSidedMarkovShift_appMatrix1_lt_appMatrix2`, and
   `not_topologicalConjugacy_appMatrix1_appMatrix2`.
2. **Conjugate Markov shifts $T_3$ and $T_4$ (lines 599–615)**:
   `appMatrix3` ($T_3$ on `Fin 3`), `appMatrix4` ($T_4$ on `Fin 2`), explicit 1-block and 2-block
   sliding block conjugacies `appConjugacy34` and `appTwoSidedConjugacy34` (Lind–Marcus
   Example 7.2.2).
3. **Non-isomorphism of $E(H(S_{T_3}))$, $E(H(S_{T_4}))$ and $H(S_{T_3})$, $H(S_{T_4})$
   (lines 616–644)**:
   `naturalLT_range_two_domain_one_appMatrix3`,
   `naturalLE_range_two_of_naturalLT_domain_one_appMatrix3`,
   `exists_naturalLT_and_not_naturalLE_appMatrix4`,
   `not_orderIso_idempotentPoset_appMatrix3_appMatrix4`, and
   `not_mulEquiv_markovInverseHull_appMatrix3_appMatrix4`.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup SymbolicDynamics.FullShift
open scoped Papers.arxiv_2102_13612

/-! ### 4. Topological Entropy Comparison and Non-Conjugacy of $X_{T_1}$ and $X_{T_2}$ -/

/-- For a `{0, 1}` transition matrix `M` with no zero rows, the word complexity of
`oneSidedMarkovShift M` at length `n + 1` equals the sum of all entries of `M ^ n`. -/
theorem wordComplexity_oneSidedMarkovShift_succ {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] [DecidableEq A]
    {M : Matrix A A ℕ} (hM : M.IsZeroOne) (hrow : HasNoZeroRows M) (n : ℕ) :
    wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) (n + 1) =
      ∑ a : A, ∑ b : A, (M ^ n) a b := by
  rw [wordComplexity_def, prefixBlocks_def,
    image_prefix_oneSidedMarkovShift_eq_admissibleWords (hasNoZeroRows_iff.mp hrow),
    natCard_admissibleWords_pow hM]

private lemma sum_col_appMatrix1 (j : Fin 3) : ∑ i : Fin 3, appMatrix1 i j = 2 := by
  simp only [appMatrix1_apply]; fin_cases j <;> decide

private lemma sum_pow_appMatrix1 (n : ℕ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (appMatrix1 ^ n) i j = 3 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ', Nat.pow_succ, ← mul_assoc, mul_comm (3 * 2 ^ n) 2, ← ih]
    calc ∑ i : Fin 3, ∑ j : Fin 3, (appMatrix1 * appMatrix1 ^ n) i j
        = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, appMatrix1 i k * (appMatrix1 ^ n) k j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Matrix.mul_apply]; exact Finset.sum_comm
      _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, appMatrix1 i k * (appMatrix1 ^ n) k j :=
          Finset.sum_comm
      _ = ∑ k : Fin 3, (∑ i : Fin 3, appMatrix1 i k) * ∑ j : Fin 3, (appMatrix1 ^ n) k j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * ∑ k : Fin 3, ∑ j : Fin 3, (appMatrix1 ^ n) k j := by
          simp_rw [sum_col_appMatrix1, ← Finset.mul_sum]

/-- The word complexity of `oneSidedMarkovShift appMatrix1` at length `n + 1` is `3 * 2 ^ n`. -/
theorem wordComplexity_oneSidedMarkovShift_appMatrix1 (n : ℕ) :
    wordComplexity (oneSidedMarkovShift appMatrix1 : Set (ℕ → Fin 3)) (n + 1) = 3 * 2 ^ n := by
  rw [wordComplexity_oneSidedMarkovShift_succ isZeroOne_appMatrix1
    hasNoZeroRows_appMatrix1, sum_pow_appMatrix1]

private lemma nonempty_oneSidedMarkovShift_appMatrix1 :
    (oneSidedMarkovShift appMatrix1 : Set (ℕ → Fin 3)).Nonempty :=
  ⟨fun _ ↦ 0, mem_oneSidedMarkovShift_iff.mpr fun _ ↦ appMatrix1_apply 0 0⟩

private lemma nonempty_oneSidedMarkovShift_appMatrix2 :
    (oneSidedMarkovShift appMatrix2 : Set (ℕ → Fin 3)).Nonempty :=
  ⟨fun _ ↦ 0, mem_oneSidedMarkovShift_iff.mpr fun _ ↦ appMatrix2_apply 0 0⟩

/-- Discrete uniformity on `Fin 3` used to compute topological cover entropy. -/
local instance instUniformSpaceFin3 : UniformSpace (Fin 3) := ⊥
local instance instDiscreteUniformityFin3 : DiscreteUniformity (Fin 3) := ⟨rfl⟩

/-- The topological entropy of `oneSidedMarkovShift appMatrix1` equals `Real.log 2`
(Section 5, line 597). -/
theorem coverEntropy_oneSidedMarkovShift_appMatrix1 :
    Dynamics.coverEntropy (shift (1 : ℕ)) (oneSidedMarkovShift appMatrix1 : Set (ℕ → Fin 3)) =
      ((Real.log 2 : ℝ) : EReal) := by
  have hne := nonempty_oneSidedMarkovShift_appMatrix1
  rw [coverEntropy_shift_eq_sInf_log_wordComplexity hne
    ((oneSidedMarkovShift appMatrix1).mapsTo 1), EReal.coe_eq_coe_iff]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 3 / ε)
    have hbdd : BddBelow ((fun n : ℕ ↦
        Real.log (wordComplexity (oneSidedMarkovShift appMatrix1 : Set (ℕ → Fin 3)) n) / n) ''
          Set.Ici 1) := by
      refine ⟨0, ?_⟩; rintro _ ⟨n, _, rfl⟩
      exact div_nonneg (log_wordComplexity_nonneg hne n) (Nat.cast_nonneg n)
    refine (csInf_le hbdd ⟨m + 1, Set.mem_Ici.mpr (Nat.succ_pos m), rfl⟩).trans ?_
    dsimp only; rw [wordComplexity_oneSidedMarkovShift_appMatrix1]
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, div_le_iff₀ hm1_pos]
    have hlog3 : Real.log 3 < ((m + 1 : ℕ) : ℝ) * ε :=
      (div_lt_iff₀ hε).mp (hm.trans (by exact_mod_cast Nat.lt_succ_self m))
    have hlog2 : (m : ℝ) * Real.log 2 ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) (Real.log_nonneg (by norm_num))
    linarith
  · refine le_csInf (Set.nonempty_Ici.image _) ?_; rintro _ ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := Set.mem_Ici.mp hn; have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    dsimp only; rw [wordComplexity_oneSidedMarkovShift_appMatrix1, le_div_iff₀ hn_pos]
    have hpow : (2 : ℝ) ^ (m + 1) ≤ ((3 * 2 ^ m : ℕ) : ℝ) := by
      push_cast; rw [pow_succ']; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, mul_comm] at hlog

private def appVec2 : Fin 3 → ℕ := ![24, 20, 9]
private lemma appVec2_step (i : Fin 3) :
    11 * appVec2 i ≤ 5 * ∑ j : Fin 3, appMatrix2 i j * appVec2 j := by
  simp only [appMatrix2_apply]; fin_cases i <;> decide
private lemma appVec2_le_twenty_four (j : Fin 3) : appVec2 j ≤ 24 := by fin_cases j <;> decide

private lemma appVec2_pow_bound (n : ℕ) (i : Fin 3) :
    11 ^ n * appVec2 i ≤ 5 ^ n * ∑ j : Fin 3, (appMatrix2 ^ n) i j * appVec2 j := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, le_refl]
  | succ n ih =>
    calc 11 ^ (n + 1) * appVec2 i = 11 ^ n * (11 * appVec2 i) := by ring
      _ ≤ 11 ^ n * (5 * ∑ k : Fin 3, appMatrix2 i k * appVec2 k) :=
        Nat.mul_le_mul_left _ (appVec2_step i)
      _ = 5 * ∑ k : Fin 3, appMatrix2 i k * (11 ^ n * appVec2 k) := by
        rw [← mul_assoc, mul_comm (11 ^ n) 5, mul_assoc, Finset.mul_sum]
        exact congrArg (5 * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
      _ ≤ 5 * ∑ k : Fin 3, appMatrix2 i k *
            (5 ^ n * ∑ j : Fin 3, (appMatrix2 ^ n) k j * appVec2 j) :=
        Nat.mul_le_mul_left 5 (Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (ih k))
      _ = 5 ^ (n + 1) * ∑ j : Fin 3, (appMatrix2 ^ (n + 1)) i j * appVec2 j := by
        rw [pow_succ', pow_succ', mul_assoc]; refine congrArg (5 * ·) ?_; rw [Finset.mul_sum]
        calc ∑ k : Fin 3, appMatrix2 i k * (5 ^ n * ∑ j : Fin 3, (appMatrix2 ^ n) k j * appVec2 j)
            = ∑ k : Fin 3, ∑ j : Fin 3,
                5 ^ n * (appMatrix2 i k * (appMatrix2 ^ n) k j * appVec2 j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin 3, 5 ^ n * ((appMatrix2 * appMatrix2 ^ n) i j * appVec2 j) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]

private lemma pow_eleven_le_pow_five_mul_wordComplexity_appMatrix2 (n : ℕ) :
    11 ^ (n + 1) ≤
      5 ^ (n + 1) *
        wordComplexity (oneSidedMarkovShift appMatrix2 : Set (ℕ → Fin 3)) (n + 1) := by
  rw [wordComplexity_oneSidedMarkovShift_succ isZeroOne_appMatrix2 hasNoZeroRows_appMatrix2]
  have hsum_v : ∑ i : Fin 3, appVec2 i = 53 := by decide
  have h1 : 24 * 11 ^ (n + 1) ≤ 5 * (11 ^ n * ∑ i : Fin 3, appVec2 i) := by
    rw [hsum_v, pow_succ']; linarith [Nat.one_le_pow n 11 (by decide)]
  have h2 : 5 * (11 ^ n * ∑ i : Fin 3, appVec2 i) ≤
      5 ^ (n + 1) * ∑ i : Fin 3, ∑ j : Fin 3, (appMatrix2 ^ n) i j * appVec2 j := by
    rw [pow_succ', mul_assoc]; refine Nat.mul_le_mul_left 5 ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ appVec2_pow_bound n i
  have h3 : 5 ^ (n + 1) * ∑ i : Fin 3, ∑ j : Fin 3, (appMatrix2 ^ n) i j * appVec2 j ≤
      24 * (5 ^ (n + 1) * ∑ i : Fin 3, ∑ j : Fin 3, (appMatrix2 ^ n) i j) := by
    rw [← mul_assoc, mul_comm 24, mul_assoc]; refine Nat.mul_le_mul_left (5 ^ (n + 1)) ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_comm 24]; exact Nat.mul_le_mul_left _ (appVec2_le_twenty_four j)
  exact Nat.le_of_mul_le_mul_left (h1.trans (h2.trans h3)) (by decide : 0 < 24)

/-- Lower bound $\log(11/5) \le h(X_{T_2})$ on the topological entropy of
`oneSidedMarkovShift appMatrix2` (Section 5, line 597). -/
theorem le_coverEntropy_oneSidedMarkovShift_appMatrix2 :
    ((Real.log (11 / 5) : ℝ) : EReal) ≤
      Dynamics.coverEntropy (shift (1 : ℕ))
        (oneSidedMarkovShift appMatrix2 : Set (ℕ → Fin 3)) := by
  have hne := nonempty_oneSidedMarkovShift_appMatrix2
  rw [coverEntropy_shift_eq_sInf_log_wordComplexity hne
    ((oneSidedMarkovShift appMatrix2).mapsTo 1), EReal.coe_le_coe_iff]
  refine le_csInf (Set.nonempty_Ici.image _) ?_; rintro _ ⟨m, hm, rfl⟩
  have hm1 : 1 ≤ m := Set.mem_Ici.mp hm; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  dsimp only; rw [le_div_iff₀ hm_pos]
  have hnat := pow_eleven_le_pow_five_mul_wordComplexity_appMatrix2 n
  have hreal : (11 / 5 : ℝ) ^ (n + 1) ≤
      (wordComplexity (oneSidedMarkovShift appMatrix2 : Set (ℕ → Fin 3)) (n + 1) : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hreal
  rwa [Real.log_pow, mul_comm] at hlog

/-- Strict topological entropy separation $h(X_{T_1}) < h(X_{T_2})$ (Section 5, line 597). -/
theorem coverEntropy_oneSidedMarkovShift_appMatrix1_lt_appMatrix2 :
    Dynamics.coverEntropy (shift (1 : ℕ)) (oneSidedMarkovShift appMatrix1 : Set (ℕ → Fin 3)) <
      Dynamics.coverEntropy (shift (1 : ℕ)) (oneSidedMarkovShift appMatrix2 : Set (ℕ → Fin 3)) := by
  refine lt_of_lt_of_le ?_ le_coverEntropy_oneSidedMarkovShift_appMatrix2
  rw [coverEntropy_oneSidedMarkovShift_appMatrix1, EReal.coe_lt_coe_iff]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- The one-sided Markov shifts of $T_1$ (`appMatrix1`) and $T_2$ (`appMatrix2`) are not
topologically conjugate, even though their inverse hulls are isomorphic (Section 5, line 597). -/
theorem not_topologicalConjugacy_appMatrix1_appMatrix2 :
    ¬ Nonempty (SubshiftEquiv (oneSidedMarkovShift appMatrix1)
      (oneSidedMarkovShift appMatrix2)) := by
  rintro ⟨e⟩
  have hle := Subshift.coverEntropy_le_of_factor e e.continuous e.toHomeomorph.surjective
    (e.map_restrictShift 1)
  exact not_lt_of_ge hle coverEntropy_oneSidedMarkovShift_appMatrix1_lt_appMatrix2

/-! ### 5. Conjugate Markov Shifts $T_3$ and $T_4$ (§5, lines 599–615) -/

/-- The transition matrix $T_3$ on $\{a, b, c\}$ (`Fin 3`, Section 5, lines 601–606). -/
def appMatrix3 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 1, 0], ![0, 0, 1], ![1, 1, 1]]
@[simp] theorem appMatrix3_apply (i j : Fin 3) :
    appMatrix3 i j = Matrix.of ![![1, 1, 0], ![0, 0, 1], ![1, 1, 1]] i j := by rfl

/-- The transition matrix $T_4$ on $\{x, y\}$ (`Fin 2`, Section 5, lines 608–612). -/
def appMatrix4 : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of ![![1, 1], ![1, 1]]
@[simp] theorem appMatrix4_apply (i j : Fin 2) :
    appMatrix4 i j = Matrix.of ![![1, 1], ![1, 1]] i j := by rfl

theorem isZeroOne_appMatrix3 : appMatrix3.IsZeroOne := by
  rw [Matrix.isZeroOne_iff]; intro i j; simp only [appMatrix3_apply]
  fin_cases i <;> fin_cases j <;> decide

theorem hasNoZeroRows_appMatrix3 : HasNoZeroRows appMatrix3 := by
  rw [hasNoZeroRows_iff]; intro a; simp only [appMatrix3_apply]
  fin_cases a; exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]

theorem isZeroOne_appMatrix4 : appMatrix4.IsZeroOne := by
  rw [Matrix.isZeroOne_iff]; intro i j; simp only [appMatrix4_apply]
  fin_cases i <;> fin_cases j <;> decide

theorem hasNoZeroRows_appMatrix4 : HasNoZeroRows appMatrix4 := by
  rw [hasNoZeroRows_iff]; intro a; simp only [appMatrix4_apply]
  fin_cases a <;> exact ⟨0, rfl⟩

/-- The 1-block recoding rule $\psi : \mathrm{Fin}\ 3 \to \mathrm{Fin}\ 2$ (Section 5, line 614). -/
def appSymbol34 (u : Fin 3) : Fin 2 := if u = 2 then 1 else 0

/-- The 2-block inverse recoding rule
$\phi : \mathrm{Fin}\ 2 \to \mathrm{Fin}\ 2 \to \mathrm{Fin}\ 3$. -/
def appSymbol43 (a b : Fin 2) : Fin 3 := if a = 1 then 2 else if b = 0 then 0 else 1

private lemma appMatrix3_appSymbol43 (a b c : Fin 2) :
    appMatrix3 (appSymbol43 a b) (appSymbol43 b c) = 1 := by
  rw [appMatrix3_apply]; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private lemma appMatrix4_eq_one (a b : Fin 2) : appMatrix4 a b = 1 := by
  rw [appMatrix4_apply]; fin_cases a <;> fin_cases b <;> rfl

private lemma appSymbol34_appSymbol43 (a b : Fin 2) : appSymbol34 (appSymbol43 a b) = a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma appSymbol43_appSymbol34 {u v : Fin 3} (h : appMatrix3 u v = 1) :
    appSymbol43 (appSymbol34 u) (appSymbol34 v) = u := by
  rw [appMatrix3_apply] at h; revert h; fin_cases u <;> fin_cases v <;> decide

/-- The 1-block sliding block map $\Psi : (G \to \mathrm{Fin}\ 3) \to (G \to \mathrm{Fin}\ 2)$. -/
def appBlockMap34 {G : Type*} (z : G → Fin 3) (n : G) : Fin 2 := appSymbol34 (z n)

/-- The 2-block sliding block map $\Phi : (G \to \mathrm{Fin}\ 2) \to (G \to \mathrm{Fin}\ 3)$. -/
def appBlockMap43 {G : Type*} [Add G] [One G] (w : G → Fin 2) (n : G) : Fin 3 :=
  appSymbol43 (w n) (w (n + 1))

private lemma continuous_appBlockMap34 {G : Type*} : Continuous (appBlockMap34 (G := G)) :=
  continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

private lemma continuous_appBlockMap43 {G : Type*} [Add G] [One G] :
    Continuous (appBlockMap43 (G := G)) := by
  refine continuous_pi fun n ↦ ?_
  change Continuous ((fun p : Fin 2 × Fin 2 ↦ appSymbol43 p.1 p.2) ∘
    fun w : G → Fin 2 ↦ (w n, w (n + 1)))
  exact continuous_of_discreteTopology.comp
    ((continuous_apply n).prodMk (continuous_apply (n + 1)))

/-- Explicit topological conjugacy between the one-sided Markov shifts of $T_3$ and $T_4$
(Lind–Marcus Example 7.2.2, Section 5, line 614). -/
def appConjugacy34 :
    SubshiftEquiv (oneSidedMarkovShift appMatrix3) (oneSidedMarkovShift appMatrix4) :=
  SubshiftEquiv.ofEquiv
    { toFun := fun z ↦ ⟨appBlockMap34 z.1,
        mem_oneSidedMarkovShift_iff.mpr fun _ ↦ appMatrix4_eq_one _ _⟩
      invFun := fun w ↦ ⟨appBlockMap43 w.1,
        mem_oneSidedMarkovShift_iff.mpr fun _ ↦ appMatrix3_appSymbol43 _ _ _⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun n ↦
        appSymbol43_appSymbol34 (mem_oneSidedMarkovShift_iff.mp z.2 n)
      right_inv := fun w ↦ Subtype.ext <| funext fun n ↦
        appSymbol34_appSymbol43 (w.1 n) (w.1 (n + 1)) }
    (Continuous.subtype_mk (continuous_appBlockMap34.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (continuous_appBlockMap43.comp continuous_subtype_val) _)
    (fun _ _ ↦ rfl)

/-- Explicit topological conjugacy between the two-sided Markov shifts of $T_3$ and $T_4$
(Lind–Marcus Example 7.2.2, Section 5, line 614). -/
def appTwoSidedConjugacy34 :
    SubshiftEquiv (twoSidedMarkovShift appMatrix3) (twoSidedMarkovShift appMatrix4) :=
  SubshiftEquiv.ofEquiv
    { toFun := fun z ↦ ⟨appBlockMap34 z.1,
        mem_twoSidedMarkovShift_iff.mpr fun _ ↦ appMatrix4_eq_one _ _⟩
      invFun := fun w ↦ ⟨appBlockMap43 w.1,
        mem_twoSidedMarkovShift_iff.mpr fun _ ↦ appMatrix3_appSymbol43 _ _ _⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun n ↦
        appSymbol43_appSymbol34 (mem_twoSidedMarkovShift_iff.mp z.2 n)
      right_inv := fun w ↦ Subtype.ext <| funext fun n ↦
        appSymbol34_appSymbol43 (w.1 n) (w.1 (n + 1)) }
    (Continuous.subtype_mk (continuous_appBlockMap34.comp continuous_subtype_val) _)
    (Continuous.subtype_mk (continuous_appBlockMap43.comp continuous_subtype_val) _)
    (fun _ _ ↦ rfl)

/-! ### 6. Non-Isomorphism of $E(H(S_{T_3}))$, $E(H(S_{T_4}))$ and $H(S_{T_3})$, $H(S_{T_4})$ -/

private lemma appMatrix3_one_row_iff (j : Fin 3) : appMatrix3 1 j = 1 ↔ j = 2 := by
  rw [appMatrix3_apply]; fin_cases j <;> decide

private lemma idempotentDom_domain_one_appMatrix3 :
    idempotentDom (markovDomainIdempotent hasNoZeroRows_appMatrix3 1) =
      {x | (markovWord x).head (markovWord_ne_nil x) = 2} := by
  rw [idempotentDom_markovDomainIdempotent]; ext x; simp only [Set.mem_ofPred_eq]
  rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix3 1 (markovWord_mem x),
    appMatrix3_one_row_iff]

private abbrev appElem3Two : NonzeroElem (MarkovSemigroup appMatrix3) :=
  MarkovSemigroup.languageEquivNonzero
    ⟨[2], singleton_mem_markovLanguage hasNoZeroRows_appMatrix3 2⟩

private lemma idempotentDom_range_two_appMatrix3 :
    idempotentDom (markovRangeIdempotent hasNoZeroRows_appMatrix3 2) =
      {x | (markovWord x).head (markovWord_ne_nil x) = 2 ∧ x ≠ appElem3Two} := by
  rw [idempotentDom_markovRangeIdempotent]; ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu, hxu⟩ ↦ ⟨by simp [hxu], fun hEq ↦ ?_⟩, fun ⟨hhead, hne⟩ ↦ ?_⟩
  · rw [hEq, markovWord_languageEquivNonzero] at hxu
    exact ne_nil_of_mem_markovLanguage hu (by simpa using hxu.symm)
  · rcases hword : markovWord x with _ | ⟨a, u⟩
    · exact (markovWord_ne_nil x hword).elim
    · have ha : a = 2 := by simpa [hword] using hhead
      subst ha
      have hu_ne : u ≠ [] := fun hu0 ↦ hne <|
        MarkovSemigroup.languageEquivNonzero.symm.injective <| Subtype.ext <| by
          simpa [hu0] using hword
      have h2u : (2 :: u) ∈ markovLanguage appMatrix3 := by rw [← hword]; exact markovWord_mem x
      exact ⟨u, right_mem_markovLanguage_of_append (u := [2]) hu_ne h2u, rfl⟩

/-- In $E(H(S_{T_3}))$, $c = \theta_c \theta_c^{-1}$ is strictly below
$b = \theta_b^{-1} \theta_b$ (Section 5, lines 632–635). -/
theorem naturalLT_range_two_domain_one_appMatrix3 :
    NaturalLT (markovRangeIdempotent hasNoZeroRows_appMatrix3 2)
      (markovDomainIdempotent hasNoZeroRows_appMatrix3 1) := by
  rw [naturalLT_idempotent_iff_idempotentDom_ssubset
    (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix3 2)
    (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix3 1),
    idempotentDom_range_two_appMatrix3, idempotentDom_domain_one_appMatrix3,
    ssubset_iff_subset_not_subset]
  refine ⟨fun _ hx ↦ hx.1, fun hsub ↦ ?_⟩
  have hmem : appElem3Two ∈ {x | (markovWord x).head (markovWord_ne_nil x) = 2} := by
    simp [appElem3Two]
  exact (hsub hmem).2 rfl

/-- In $E(H(S_{T_3}))$, every idempotent $e < b$ satisfies $e \le c$ (Section 5, lines 632–641). -/
theorem naturalLE_range_two_of_naturalLT_domain_one_appMatrix3 {e : MarkovInverseHull appMatrix3}
    (he : e ∈ idempotents (MarkovInverseHull appMatrix3))
    (hlt : NaturalLT e (markovDomainIdempotent hasNoZeroRows_appMatrix3 1)) :
    NaturalLE e (markovRangeIdempotent hasNoZeroRows_appMatrix3 2) := by
  have hb_id := markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix3 1
  have hc_id := markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix3 2
  rw [naturalLE_idempotent_iff_idempotentDom_subset he hc_id, idempotentDom_range_two_appMatrix3]
  have hssub := (naturalLT_idempotent_iff_idempotentDom_ssubset he hb_id).mp hlt
  have hnot_mem : appElem3Two ∉ idempotentDom e := fun h2 ↦ by
    have he0 : e ≠ 0 := fun h0 ↦ by rw [h0, idempotentDom_zero] at h2; exact h2
    obtain ⟨s, hs, xs, hxs, rfl⟩ :=
      exists_idempotent_markovNormalForm_of_ne_zero hasNoZeroRows_appMatrix3 he he0
    rcases s with _ | ⟨a, s'⟩
    · rw [markovNormalForm_nil_nil, idempotentDom_def,
        dom_unop_markovDomainProd_of_ne_nil hasNoZeroRows_appMatrix3 hxs,
        Set.mem_ofPred_eq] at h2
      refine (ssubset_iff_subset_not_subset.mp hssub).2 fun x hx ↦ ?_
      rw [idempotentDom_domain_one_appMatrix3, Set.mem_ofPred_eq] at hx
      rw [markovNormalForm_nil_nil, idempotentDom_def,
        dom_unop_markovDomainProd_of_ne_nil hasNoZeroRows_appMatrix3 hxs, Set.mem_ofPred_eq]
      intro d hd
      rw [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix3 d (markovWord_mem x), hx]
      have hd2 := h2 d hd
      rwa [cons_mem_markovLanguage_iff hasNoZeroRows_appMatrix3 d (markovWord_mem appElem3Two),
        head_markovWord_languageEquivNonzero] at hd2
    · change appElem3Two ∈
        (markovNormalForm hasNoZeroRows_appMatrix3 (a :: s') hs xs (a :: s') hs :
          (PartialPerm _)ᵐᵒᵖ).unop.dom at h2
      rw [dom_unop_markovNormalForm hasNoZeroRows_appMatrix3 _ hs hxs _ hs,
        Set.mem_ofPred_eq] at h2
      rcases h2 with ⟨u, hu, hEq, _, _⟩
      change markovWord appElem3Two = (a :: s') ++ u at hEq
      rw [markovWord_languageEquivNonzero] at hEq
      have hnil : s' ++ u = [] :=
        (List.cons.inj (by simpa using hEq : [2] = a :: (s' ++ u))).2.symm
      exact List.append_ne_nil_of_right_ne_nil s' (ne_nil_of_mem_markovLanguage hu) hnil
  intro x hx; have hxb := hssub.subset hx
  rw [idempotentDom_domain_one_appMatrix3, Set.mem_ofPred_eq] at hxb
  exact ⟨hxb, fun hEq ↦ hnot_mem (hEq ▸ hx)⟩

private lemma isChain_appMatrix4 :
    ∀ (w : List (Fin 2)), w.IsChain (fun a b ↦ appMatrix4 a b = 1)
  | [] => List.IsChain.nil
  | [_] => List.IsChain.singleton _
  | a :: b :: t => List.IsChain.cons_cons (appMatrix4_eq_one a b) (isChain_appMatrix4 (b :: t))

private lemma mem_markovLanguage_appMatrix4_iff {w : List (Fin 2)} :
    w ∈ markovLanguage appMatrix4 ↔ w ≠ [] := by
  rw [mem_markovLanguage_iff_isChain hasNoZeroRows_appMatrix4]
  exact and_iff_left (isChain_appMatrix4 w)

private lemma mem_markovLanguageWithOne_appMatrix4 (w : List (Fin 2)) :
    w ∈ markovLanguageWithOne appMatrix4 := by
  rw [mem_markovLanguageWithOne_iff, mem_markovLanguage_appMatrix4_iff]; exact em (w = [])

private def prefixDom4 (s : List (Fin 2)) : Set (NonzeroElem (MarkovSemigroup appMatrix4)) :=
  {x | ∃ u ∈ markovLanguage appMatrix4, markovWord x = s ++ u}

private noncomputable def prefixIdem4 (s : List (Fin 2)) : MarkovInverseHull appMatrix4 :=
  markovNormalForm hasNoZeroRows_appMatrix4 s (mem_markovLanguageWithOne_appMatrix4 s) [0]
    s (mem_markovLanguageWithOne_appMatrix4 s)

private lemma prefixIdem4_mem_idempotents (s : List (Fin 2)) :
    prefixIdem4 s ∈ idempotents (MarkovInverseHull appMatrix4) :=
  markovNormalForm_self_mem_idempotents hasNoZeroRows_appMatrix4 s
    (mem_markovLanguageWithOne_appMatrix4 s) [0]

private lemma idempotentDom_markovNormalForm_appMatrix4 (s : List (Fin 2))
    (hs : s ∈ markovLanguageWithOne appMatrix4) {xs : List (Fin 2)} (hxs : xs ≠ []) :
    idempotentDom (markovNormalForm hasNoZeroRows_appMatrix4 s hs xs s hs) = prefixDom4 s := by
  rw [idempotentDom_def, dom_unop_markovNormalForm hasNoZeroRows_appMatrix4 s hs hxs s hs]
  ext x; simp only [prefixDom4, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu, hxu, _, _⟩ ↦ ⟨u, hu, hxu⟩, fun ⟨u, hu, hxu⟩ ↦ ⟨u, hu, hxu, ?_, ?_⟩⟩
  · rw [mem_markovLanguage_appMatrix4_iff]
    exact List.append_ne_nil_of_right_ne_nil s (ne_nil_of_mem_markovLanguage hu)
  · intro c _; rw [mem_markovLanguage_appMatrix4_iff]; exact List.cons_ne_nil c u

private lemma idempotentDom_prefixIdem4 (s : List (Fin 2)) :
    idempotentDom (prefixIdem4 s) = prefixDom4 s :=
  idempotentDom_markovNormalForm_appMatrix4 s (mem_markovLanguageWithOne_appMatrix4 s)
    (List.cons_ne_nil 0 [])

private noncomputable def appElem4 (w : List (Fin 2)) (hw : w ≠ []) :
    NonzeroElem (MarkovSemigroup appMatrix4) :=
  MarkovSemigroup.languageEquivNonzero ⟨w, mem_markovLanguage_appMatrix4_iff.mpr hw⟩

@[simp] private lemma markovWord_appElem4 (w : List (Fin 2)) (hw : w ≠ []) :
    markovWord (appElem4 w hw) = w :=
  markovWord_languageEquivNonzero w (mem_markovLanguage_appMatrix4_iff.mpr hw)

private lemma appElem4_append_pair_mem_prefixDom4 (s : List (Fin 2)) (a b : Fin 2) :
    appElem4 (s ++ [a, b]) (List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil a [b])) ∈
      prefixDom4 (s ++ [a]) := by
  rw [prefixDom4, Set.mem_ofPred_eq, markovWord_appElem4]
  exact ⟨[b], mem_markovLanguage_appMatrix4_iff.mpr (List.cons_ne_nil b []),
    by simp [List.append_assoc]⟩

private lemma naturalLT_prefixIdem4_append_singleton (s : List (Fin 2)) (a : Fin 2) :
    NaturalLT (prefixIdem4 (s ++ [a])) (prefixIdem4 s) := by
  rw [naturalLT_idempotent_iff_idempotentDom_ssubset (prefixIdem4_mem_idempotents _)
    (prefixIdem4_mem_idempotents _), idempotentDom_prefixIdem4, idempotentDom_prefixIdem4,
    ssubset_iff_subset_not_subset]
  refine ⟨fun x ⟨u, _, hxu⟩ ↦ ⟨a :: u,
    mem_markovLanguage_appMatrix4_iff.mpr (List.cons_ne_nil a u),
    by simpa [List.append_assoc] using hxu⟩, fun hsub ↦ ?_⟩
  let b : Fin 2 := a + 1; have hba : b ≠ a := by fin_cases a <;> decide
  have hsb_ne : s ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil b [])
  have hmem_s : appElem4 (s ++ [b]) hsb_ne ∈ prefixDom4 s :=
    ⟨[b], mem_markovLanguage_appMatrix4_iff.mpr (List.cons_ne_nil b []),
      markovWord_appElem4 (s ++ [b]) hsb_ne⟩
  rcases hsub hmem_s with ⟨u, _, hEq⟩
  rw [markovWord_appElem4, List.append_assoc, List.append_cancel_left_eq] at hEq
  exact hba (by simpa using congrArg List.head? hEq)

private lemma prefix_of_append_eq_zero_and_one :
    ∀ (s t u₀ u₁ : List (Fin 2)), s ++ [0, 0] = t ++ u₀ → s ++ [1, 0] = t ++ u₁ → t <+: s
  | s, [], _, _, _, _ => List.nil_prefix
  | [], a :: t, u₀, u₁, h0, h1 => by
    have ha0 : a = 0 := by simpa using congrArg List.head? h0.symm
    have ha1 : a = 1 := by simpa using congrArg List.head? h1.symm
    exact absurd (ha0.symm.trans ha1) (by decide)
  | b :: s, a :: t, u₀, u₁, h0, h1 => by
    simp only [List.cons_append, List.cons.injEq] at h0 h1
    obtain ⟨r, hr⟩ := prefix_of_append_eq_zero_and_one s t u₀ u₁ h0.2 h1.2
    exact ⟨r, by simp [h0.1, hr]⟩

/-- In $E(H(S_{T_4}))$, for every $b, c \in E(H(S_{T_4}))$ with $c < b$, there exists an idempotent
$e < b$ such that $e \not\le c$ (Section 5, lines 625–631). -/
theorem exists_naturalLT_and_not_naturalLE_appMatrix4 {b c : MarkovInverseHull appMatrix4}
    (hb : b ∈ idempotents (MarkovInverseHull appMatrix4))
    (hc : c ∈ idempotents (MarkovInverseHull appMatrix4)) (hlt : NaturalLT c b) :
    ∃ e ∈ idempotents (MarkovInverseHull appMatrix4), NaturalLT e b ∧ ¬ NaturalLE e c := by
  have hb0 : b ≠ 0 := fun h0 ↦
    (ssubset_iff_subset_not_subset.mp
      ((naturalLT_idempotent_iff_idempotentDom_ssubset hc hb).mp hlt)).2
      (by rw [h0, idempotentDom_zero]; exact Set.empty_subset _)
  obtain ⟨s, hs, xs, hxs, rfl⟩ :=
    exists_idempotent_markovNormalForm_of_ne_zero hasNoZeroRows_appMatrix4 hb hb0
  have hb_eq : markovNormalForm hasNoZeroRows_appMatrix4 s hs xs s hs = prefixIdem4 s :=
    (idempotent_eq_iff_idempotentDom_eq hb (prefixIdem4_mem_idempotents s)).mpr
      ((idempotentDom_markovNormalForm_appMatrix4 s hs hxs).trans
        (idempotentDom_prefixIdem4 s).symm)
  rw [hb_eq] at hb hlt ⊢; by_contra! hle_all
  have hsub : ∀ a : Fin 2, prefixDom4 (s ++ [a]) ⊆ idempotentDom c := fun a ↦ by
    rw [← idempotentDom_prefixIdem4]
    exact (naturalLE_idempotent_iff_idempotentDom_subset (prefixIdem4_mem_idempotents _) hc).mp
      (hle_all (prefixIdem4 (s ++ [a])) (prefixIdem4_mem_idempotents _)
        (naturalLT_prefixIdem4_append_singleton s a))
  have hx0_c := hsub 0 (appElem4_append_pair_mem_prefixDom4 s 0 0)
  have hx1_c := hsub 1 (appElem4_append_pair_mem_prefixDom4 s 1 0)
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, idempotentDom_zero] at hx0_c; exact hx0_c
  obtain ⟨t, ht, ys, hys, rfl⟩ :=
    exists_idempotent_markovNormalForm_of_ne_zero hasNoZeroRows_appMatrix4 hc hc0
  rw [idempotentDom_markovNormalForm_appMatrix4 t ht hys] at hx0_c hx1_c
  rcases hx0_c with ⟨u₀, _, hu₀⟩; rcases hx1_c with ⟨u₁, _, hu₁⟩
  rw [markovWord_appElem4] at hu₀ hu₁
  obtain ⟨r, rfl⟩ := prefix_of_append_eq_zero_and_one s t u₀ u₁ hu₀ hu₁
  refine hlt.not_naturalLE ?_
  rw [naturalLE_idempotent_iff_idempotentDom_subset hb hc, idempotentDom_prefixIdem4,
    idempotentDom_markovNormalForm_appMatrix4 t ht hys]
  rintro x ⟨u, hu, hxu⟩
  exact ⟨r ++ u, mem_markovLanguage_appMatrix4_iff.mpr
    (List.append_ne_nil_of_right_ne_nil r (ne_nil_of_mem_markovLanguage hu)),
    by simpa [List.append_assoc] using hxu⟩

private lemma idempotentPoset_le_iff_naturalLE {S : Type*} [InverseSemigroup S]
    {e f : IdempotentPoset S} : e ≤ f ↔ NaturalLE e.val f.val := by
  rw [IdempotentPoset.le_iff_mul_eq_left,
    naturalLE_idempotent_iff_mul_eq (mem_idempotents_iff.mpr e.isIdempotent)
      (mem_idempotents_iff.mpr f.isIdempotent), eq_comm]

private lemma idempotentPoset_lt_iff_naturalLT {S : Type*} [InverseSemigroup S]
    {e f : IdempotentPoset S} : e < f ↔ NaturalLT e.val f.val := by
  rw [lt_iff_le_and_ne, naturalLT_iff, idempotentPoset_le_iff_naturalLE]
  refine and_congr_right' (not_iff_not.mpr ⟨fun h ↦ congrArg IdempotentPoset.val h, fun h ↦ ?_⟩)
  cases e; cases f; congr

/-- The idempotent semilattices $E(H(S_{T_3}))$ and $E(H(S_{T_4}))$ are not order-isomorphic
(Section 5, lines 616–644). -/
theorem not_orderIso_idempotentPoset_appMatrix3_appMatrix4 :
    ¬ Nonempty (IdempotentPoset (MarkovInverseHull appMatrix3) ≃o
      IdempotentPoset (MarkovInverseHull appMatrix4)) := by
  rintro ⟨φ⟩
  let b₃ : IdempotentPoset (MarkovInverseHull appMatrix3) :=
    ⟨markovDomainIdempotent hasNoZeroRows_appMatrix3 1,
      mem_idempotents_iff.mp (markovDomainIdempotent_mem_idempotents hasNoZeroRows_appMatrix3 1)⟩
  let c₃ : IdempotentPoset (MarkovInverseHull appMatrix3) :=
    ⟨markovRangeIdempotent hasNoZeroRows_appMatrix3 2,
      mem_idempotents_iff.mp (markovRangeIdempotent_mem_idempotents hasNoZeroRows_appMatrix3 2)⟩
  have hlt₄ : NaturalLT (φ c₃).val (φ b₃).val :=
    idempotentPoset_lt_iff_naturalLT.mp
      (φ.lt_iff_lt.mpr (idempotentPoset_lt_iff_naturalLT.mpr
        naturalLT_range_two_domain_one_appMatrix3))
  obtain ⟨e, he, heltb, hnot_lec⟩ := exists_naturalLT_and_not_naturalLE_appMatrix4
    (mem_idempotents_iff.mp (φ b₃).isIdempotent)
    (mem_idempotents_iff.mp (φ c₃).isIdempotent) hlt₄
  let e₄ : IdempotentPoset (MarkovInverseHull appMatrix4) := ⟨e, mem_idempotents_iff.mp he⟩
  have hsymm_lt : NaturalLT (φ.symm e₄).val b₃.val :=
    idempotentPoset_lt_iff_naturalLT.mp
      (φ.symm_apply_lt.mpr (idempotentPoset_lt_iff_naturalLT.mpr heltb))
  have hsymm_le : NaturalLE (φ.symm e₄).val c₃.val :=
    naturalLE_range_two_of_naturalLT_domain_one_appMatrix3
      (mem_idempotents_iff.mp (φ.symm e₄).isIdempotent) hsymm_lt
  exact hnot_lec (idempotentPoset_le_iff_naturalLE.mp
    (φ.symm_apply_le.mp (idempotentPoset_le_iff_naturalLE.mpr hsymm_le)))

/-- Any multiplicative equivalence between semigroups induces an order isomorphism between their
Rees idempotent posets. -/
def MulEquiv.idempotentPosetOrderIso {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    (ψ : S₁ ≃* S₂) : IdempotentPoset S₁ ≃o IdempotentPoset S₂ where
  toFun e := ⟨ψ e.val, by change ψ e.val * ψ e.val = ψ e.val; rw [← map_mul, e.isIdempotent]⟩
  invFun f := ⟨ψ.symm f.val, by
    change ψ.symm f.val * ψ.symm f.val = ψ.symm f.val; rw [← map_mul, f.isIdempotent]⟩
  left_inv e := by cases e; simp
  right_inv f := by cases f; simp
  map_rel_iff' {e f} := by
    simp only [Equiv.coe_fn_mk, IdempotentPoset.le_iff, ← map_mul, ψ.injective.eq_iff]

/-- The inverse hulls $H(S_{T_3})$ and $H(S_{T_4})$ are not isomorphic as semigroups (Section 5,
lines 614–644). -/
theorem not_mulEquiv_markovInverseHull_appMatrix3_appMatrix4 :
    ¬ Nonempty (MarkovInverseHull appMatrix3 ≃* MarkovInverseHull appMatrix4) := by
  rintro ⟨ψ⟩
  exact not_orderIso_idempotentPoset_appMatrix3_appMatrix4 ⟨MulEquiv.idempotentPosetOrderIso ψ⟩

end Papers.arxiv_2102_13612
