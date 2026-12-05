module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian R. La Cour, James E. Troupe, Hans M.
   Mark, "Classical Simulated Annealing Using Quantum Analogues", arXiv:2104.14502,
   https://arxiv.org/abs/2104.14502, DOI: https://doi.org/10.1007/s10955-016-1570-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2104_14502.BenchmarkProblems
public import Papers.arxiv_2104_14502.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Reduced Annealing Times: Exact Brute-Force Probability and Repetition Suboptimality
(`arXiv:2104.14502`)

This module formalizes Section 4 of Brian R. La Cour, James E. Troupe, and Hans M. Mark,
*Classical Simulated Annealing Using Quantum Analogues* (`arXiv:2104.14502`,
`paper.md`, lines 157–191), directly bridging `Cslib.Probability.PMF`
and `TauCeti.Probability.hypergeometricMeasure`:

* Uniform without-replacement brute-force sampling `bruteForceSamplePMF` on `K`-element subsets
  of a finite state space `α` (`N = Fintype.card α`), and its hit probability
  `bruteForceHitProb G K` of encountering at least one optimal state in `G`.
* Exact identification of `bruteForceHitProb G K` with
  `(TauCeti.Probability.hypergeometricMeasure N G.card K).real (Set.Ici 1)`.
* **Eq. (5) (`paper.md:162`)**: for `|G| = 2` (as in zero-field spin glasses via `ℤ₂` spin-flip
  symmetry `G = {s₀, negSpin s₀}`), both equalities
  `p_K = (2 * choose (N - 2) (K - 1) + choose (N - 2) (K - 2)) / choose N K =
   K (2N - K - 1) / (N (N - 1))`, together with the boundary identities `p_N = 1` and `p_1 = 2 / N`
  (`paper.md:177`), monotonicity, and range `[0, 1]`.
* **Suboptimality of repeated shorter brute-force runs (`paper.md:190`)**:
  `1 - (1 - p_{K'})^(K / K') ≤ p_K` for all `2 ≤ N`, `1 ≤ K'`, `K ≤ N`, `K' ∣ K`; strict
  inequality `<` whenever `3 ≤ N` and `K' < K` (with sharpness at `N = 2`, `K' = 1`, `K = 2`);
  generalization to arbitrary ground-state degeneracy `g ≤ N` via
  `TauCeti.Probability.hypergeometricMeasure`; and the contrast criterion showing when multiple
  shorter runs are advantageous for annealing algorithms with slower decay.
-/

public section

namespace Papers.arxiv_2104_14502

open MeasureTheory TauCeti.Probability
open scoped ENNReal

/-! ### Uniform Without-Replacement Brute-Force Sampling -/

/-- The family of `K`-element subsets of `α` intersecting the target solution set `G`. -/
def bruteForceHitFinsets {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset α) (K : ℕ) : Finset (Finset α) :=
  (Finset.univ.powersetCard K).filter fun A ↦ (A ∩ G).Nonempty

/-- The exact brute-force success probability of hitting at least one element of `G` when drawing
`K` distinct states uniformly without replacement from `α` (`paper.md:159–162`). -/
noncomputable def bruteForceHitProb {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset α) (K : ℕ) : ℝ :=
  ((bruteForceHitFinsets G K).card : ℝ) / ((Fintype.card α).choose K : ℝ)

/-- Uniform `PMF` over all `K`-element subsets of `α` (`K ≤ Fintype.card α`). -/
noncomputable def bruteForceSamplePMF {α : Type*} [Fintype α]
    (K : ℕ) (hK : K ≤ Fintype.card α) : PMF (Finset α) :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.univ.powersetCard K)
    (Finset.powersetCard_nonempty.mpr (by simpa using hK))

/-- The total `bruteForceSamplePMF` mass of hitting `G` equals `bruteForceHitProb G K`. -/
theorem bruteForceSamplePMF_hit_prob {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset α) {K : ℕ} (hK : K ≤ Fintype.card α) :
    (∑ A ∈ bruteForceHitFinsets G K, bruteForceSamplePMF K hK A).toReal =
      bruteForceHitProb G K := by
  have hterm : ∀ A ∈ bruteForceHitFinsets G K,
      bruteForceSamplePMF K hK A = (((Fintype.card α).choose K : ℝ≥0∞))⁻¹ := by
    intro A hA
    have hmem : A ∈ (Finset.univ : Finset α).powersetCard K :=
      (Finset.mem_filter.mp hA).1
    unfold bruteForceSamplePMF
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hmem,
      Finset.card_powersetCard, Finset.card_univ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  rfl

/-- Exact complement counting identity for without-replacement subsets hitting `G`:
`#(hit subsets) + choose (N - |G|) K = choose N K`. -/
theorem card_bruteForceHitFinsets_add_choose {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset α) (K : ℕ) :
    (bruteForceHitFinsets G K).card + (Fintype.card α - G.card).choose K =
      (Fintype.card α).choose K := by
  have hcomp :
      ((Finset.univ : Finset α).powersetCard K).filter (fun A ↦ ¬ (A ∩ G).Nonempty) =
        (Finset.univ \ G).powersetCard K := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.not_nonempty_iff_eq_empty, Finset.subset_sdiff]
    constructor
    · rintro ⟨hcard, hdisj⟩
      exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr hdisj, hcard⟩
    · rintro ⟨hdisj, hcard⟩
      exact ⟨hcard, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α).powersetCard K) (p := fun A ↦ (A ∩ G).Nonempty)
  rw [hcomp, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff_of_subset
    (Finset.subset_univ G), Finset.card_univ] at hsum
  exact hsum

/-- Complement formula for `bruteForceHitProb` when `K ≤ Fintype.card α`. -/
theorem bruteForceHitProb_eq_one_sub {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset α) {K : ℕ} (hK : K ≤ Fintype.card α) :
    bruteForceHitProb G K =
      1 - (((Fintype.card α - G.card).choose K : ℝ) / ((Fintype.card α).choose K : ℝ)) := by
  unfold bruteForceHitProb
  have hpos : ((Fintype.card α).choose K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hK)
  have hnat := card_bruteForceHitFinsets_add_choose G K
  have hreal : ((bruteForceHitFinsets G K).card : ℝ) +
      ((Fintype.card α - G.card).choose K : ℝ) = ((Fintype.card α).choose K : ℝ) := by
    exact_mod_cast hnat
  field_simp [hpos]
  linarith

/-- Exact bridge to `TauCeti.Probability.hypergeometricMeasure`: for any `G : Finset α` and
`K ≤ Fintype.card α`, `bruteForceHitProb G K` equals the hypergeometric probability of drawing
at least `1` marked element (`Set.Ici 1`). -/
theorem bruteForceHitProb_eq_hypergeometric {α : Type*} [Fintype α] [DecidableEq α]
    (G : Finset α) {K : ℕ} (hK : K ≤ Fintype.card α) :
    bruteForceHitProb G K =
      (hypergeometricMeasure (Fintype.card α) G.card K).real (Set.Ici 1) := by
  have hg : G.card ≤ Fintype.card α := Finset.card_le_univ G
  have : IsProbabilityMeasure (hypergeometricMeasure (Fintype.card α) G.card K) :=
    isProbabilityMeasure_hypergeometricMeasure hg hK
  have hset : (Set.Ici (1 : ℕ)) = ({0} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    hypergeometricMeasure_real_singleton hg 0, ite_eq_left (Nat.zero_le K),
    Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
    bruteForceHitProb_eq_one_sub G hK]

/-! ### Exact Eq. (5) Formulas for Two Optimal Solutions (`paper.md:159–177`) -/

/-- Closed-form brute-force success probability with two solutions (Eq. (5), `paper.md:162`):
`p_K = K (2N - K - 1) / (N (N - 1))`. -/
noncomputable def bruteForceProb (N K : ℕ) : ℝ :=
  (K : ℝ) * (2 * (N : ℝ) - (K : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Explicit rational evaluation formula for `bruteForceProb`. -/
theorem bruteForceProb_eq (N K : ℕ) :
    bruteForceProb N K =
      (K : ℝ) * (2 * (N : ℝ) - (K : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rfl

/-- Combinatorial identity (numerator of the first expression in Eq. (5), `paper.md:162`):
for `|G| = 2` and `2 ≤ K ≤ N`, `#(hit subsets) = 2 * choose (N - 2) (K - 1) +
choose (N - 2) (K - 2)`. -/
theorem card_bruteForceHitFinsets_two {α : Type*} [Fintype α] [DecidableEq α]
    {G : Finset α} (hG : G.card = 2) {K : ℕ} (hK2 : 2 ≤ K) :
    (bruteForceHitFinsets G K).card =
      2 * (Fintype.card α - 2).choose (K - 1) + (Fintype.card α - 2).choose (K - 2) := by
  have hN : 2 ≤ Fintype.card α := by
    calc
      2 = G.card := hG.symm
      _ ≤ Fintype.card α := Finset.card_le_univ G
  have hcomp := card_bruteForceHitFinsets_add_choose G K
  rw [hG] at hcomp
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 2 := ⟨Fintype.card α - 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  have hpascal :
      (m + 2).choose (j + 2) =
        m.choose (j + 2) + 2 * m.choose (j + 1) + m.choose j := by
    rw [Nat.choose_succ_succ (m + 1) (j + 1), Nat.choose_succ_succ m (j + 1),
      Nat.choose_succ_succ m j]
    ring
  have hm_sub : Fintype.card α - 2 = m := by omega
  have hj1 : K - 1 = j + 1 := by omega
  have hj2 : K - 2 = j := by omega
  have hcomp' : (bruteForceHitFinsets G K).card + m.choose (j + 2) = (m + 2).choose (j + 2) := by
    rw [← hm, ← hm_sub, ← hj]
    exact hcomp
  rw [hm_sub, hj1, hj2]
  omega

/-- At `K = 1` with `|G| = 2`, exactly `2` singleton subsets intersect `G`. -/
theorem card_bruteForceHitFinsets_two_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : Finset α} (hG : G.card = 2) :
    (bruteForceHitFinsets G 1).card = 2 := by
  have hN : 2 ≤ Fintype.card α := by
    calc
      2 = G.card := hG.symm
      _ ≤ Fintype.card α := Finset.card_le_univ G
  have hcomp := card_bruteForceHitFinsets_add_choose G 1
  rw [hG, Nat.choose_one_right, Nat.choose_one_right] at hcomp
  omega

/-- Key single-step binomial ratio identity in `ℕ`:
`M * choose (M - 1) K = (M - K) * choose M K` for `1 ≤ M` and `K ≤ M`. -/
private theorem mul_choose_pred_eq {M K : ℕ} (hM : 1 ≤ M) (hK : K ≤ M) :
    M * (M - 1).choose K = (M - K) * M.choose K := by
  by_cases hKM : K = M
  · rcases hKM with rfl
    have hlt : K - 1 < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.sub_self, mul_zero, zero_mul]
  · have hK' : K ≤ M - 1 := by omega
    have hfac1 := Nat.choose_mul_factorial_mul_factorial hK'
    have hfac2 := Nat.choose_mul_factorial_mul_factorial hK
    have hMfac : M * (M - 1).factorial = M.factorial := by
      cases M with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hsubfac : (M - K) * (M - 1 - K).factorial = (M - K).factorial := by
      have hsub_eq : M - K = (M - 1 - K) + 1 := by omega
      conv_rhs => rw [hsub_eq, Nat.factorial_succ]
      rw [hsub_eq]
    have hmul :
        (M * (M - 1).choose K) * (K.factorial * (M - K).factorial) =
          ((M - K) * M.choose K) * (K.factorial * (M - K).factorial) := by
      calc
        (M * (M - 1).choose K) * (K.factorial * (M - K).factorial)
            = M * (M - 1).choose K * (K.factorial * ((M - K) * (M - 1 - K).factorial)) := by
              rw [hsubfac]
        _ = (M - K) * (M * ((M - 1).choose K * K.factorial * (M - 1 - K).factorial)) := by ring
        _ = (M - K) * (M * (M - 1).factorial) := by rw [hfac1]
        _ = (M - K) * M.factorial := by rw [hMfac]
        _ = (M - K) * (M.choose K * K.factorial * (M - K).factorial) := by rw [← hfac2]
        _ = ((M - K) * M.choose K) * (K.factorial * (M - K).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos K) (Nat.factorial_pos (M - K))) hmul

/-- Two-step binomial ratio identity in `ℕ`:
`N * (N - 1) * choose (N - 2) K = (N - K) * (N - K - 1) * choose N K` for `2 ≤ N`, `K ≤ N`. -/
private theorem mul_choose_sub_two_eq {N K : ℕ} (hN : 2 ≤ N) (hK : K ≤ N) :
    N * (N - 1) * (N - 2).choose K = (N - K) * (N - K - 1) * N.choose K := by
  by_cases hK1 : K ≤ N - 1
  · have h1 := mul_choose_pred_eq (M := N) (K := K) (by omega) hK
    have h2 := mul_choose_pred_eq (M := N - 1) (K := K) (by omega) hK1
    have hsub : N - 1 - 1 = N - 2 := by omega
    have hsub2 : N - 1 - K = N - K - 1 := by omega
    rw [hsub, hsub2] at h2
    calc
      N * (N - 1) * (N - 2).choose K = N * ((N - 1) * (N - 2).choose K) := by ring
      _ = N * ((N - K - 1) * (N - 1).choose K) := by rw [h2]
      _ = (N - K - 1) * (N * (N - 1).choose K) := by ring
      _ = (N - K - 1) * ((N - K) * N.choose K) := by rw [h1]
      _ = (N - K) * (N - K - 1) * N.choose K := by ring
  · have hKN : K = N := by omega
    rcases hKN with rfl
    have hlt : K - 2 < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.sub_self, mul_zero, zero_mul, zero_mul]

/-- Exact complement ratio identity in `ℝ` for two solutions:
`1 - choose (N - 2) K / choose N K = bruteForceProb N K` (`2 ≤ N`, `K ≤ N`). -/
theorem one_sub_choose_sub_two_div_eq_bruteForceProb {N K : ℕ} (hN : 2 ≤ N) (hK : K ≤ N) :
    1 - ((N - 2).choose K : ℝ) / (N.choose K : ℝ) = bruteForceProb N K := by
  have hnat := mul_choose_sub_two_eq hN hK
  have hreal :
      (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose K : ℝ) =
        ((N : ℝ) - (K : ℝ)) * ((N : ℝ) - (K : ℝ) - 1) * (N.choose K : ℝ) := by
    by_cases hK1 : K ≤ N - 1
    · have hcast :
          ((N * (N - 1) * (N - 2).choose K : ℕ) : ℝ) =
            (((N - K) * (N - K - 1) * N.choose K : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hK,
        Nat.cast_sub (by omega : 1 ≤ N - K)] at hcast
      exact hcast
    · have hKN : K = N := by omega
      rcases hKN with rfl
      have hlt : K - 2 < K := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hC0 : (N.choose K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hK)
  have hdiv : ((N - 2).choose K : ℝ) / (N.choose K : ℝ) =
      ((N : ℝ) - (K : ℝ)) * ((N : ℝ) - (K : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [div_eq_div_iff hC0 (mul_ne_zero hN0 hN1)]
    linarith
  rw [hdiv]
  unfold bruteForceProb
  field_simp [hN0, hN1]
  ring

/-- Second equality of Eq. (5) (`paper.md:162`): for `2 ≤ N` and `2 ≤ K ≤ N`,
`(2 * choose (N - 2) (K - 1) + choose (N - 2) (K - 2)) / choose N K =
 K (2N - K - 1) / (N (N - 1))`. -/
theorem eq5_binomial_eq_bruteForceProb {N K : ℕ} (hN : 2 ≤ N) (hK2 : 2 ≤ K) (hK : K ≤ N) :
    (2 * ((N - 2).choose (K - 1) : ℝ) + ((N - 2).choose (K - 2) : ℝ)) / (N.choose K : ℝ) =
      bruteForceProb N K := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  have hpascal :
      (m + 2).choose (j + 2) =
        m.choose (j + 2) + 2 * m.choose (j + 1) + m.choose j := by
    rw [Nat.choose_succ_succ (m + 1) (j + 1), Nat.choose_succ_succ m (j + 1),
      Nat.choose_succ_succ m j]
    ring
  have hC0 : ((m + 2).choose (j + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hK)
  have hreal :
      (2 * (m.choose (j + 1) : ℝ) + (m.choose j : ℝ)) =
        ((m + 2).choose (j + 2) : ℝ) - (m.choose (j + 2) : ℝ) := by
    have hcast : (((m + 2).choose (j + 2) : ℕ) : ℝ) =
        ((m.choose (j + 2) + 2 * m.choose (j + 1) + m.choose j : ℕ) : ℝ) := by
      exact_mod_cast hpascal
    push_cast at hcast
    linarith
  have hm : m + 2 - 2 = m := by omega
  have hj1 : j + 2 - 1 = j + 1 := by omega
  have hj2 : j + 2 - 2 = j := by omega
  rw [hm, hj1, hj2, hreal, sub_div, div_self hC0, ← hm]
  exact one_sub_choose_sub_two_div_eq_bruteForceProb hN hK

/-- Full Eq. (5) theorem (`paper.md:159–163`): for any finite state space `α` of cardinality `N`,
any `2`-element solution set `G`, and any `K ≤ N`, `bruteForceHitProb G K = bruteForceProb N K`. -/
theorem bruteForceHitProb_two_eq {α : Type*} [Fintype α] [DecidableEq α]
    {G : Finset α} (hG : G.card = 2) {K : ℕ} (hK : K ≤ Fintype.card α) :
    bruteForceHitProb G K = bruteForceProb (Fintype.card α) K := by
  have hN : 2 ≤ Fintype.card α := by
    calc
      2 = G.card := hG.symm
      _ ≤ Fintype.card α := Finset.card_le_univ G
  rw [bruteForceHitProb_eq_one_sub G hK, hG]
  exact one_sub_choose_sub_two_div_eq_bruteForceProb hN hK

/-- Specialization of Eq. (5) to a `ℤ₂`-symmetric ground-state pair `{s₀, negSpin s₀}` in
`SpinConfig n` (`N = 2^n`, `n ≥ 1`, `paper.md:159–163`). -/
theorem bruteForceHitProb_spinPair_eq {n : ℕ} (hn : 0 < n) (s₀ : SpinConfig n)
    {K : ℕ} (hK : K ≤ 2 ^ n) :
    bruteForceHitProb ({s₀, negSpin s₀} : Finset (SpinConfig n)) K =
      bruteForceProb (2 ^ n) K := by
  have hcard : ({s₀, negSpin s₀} : Finset (SpinConfig n)).card = 2 :=
    Finset.card_pair (negSpin_ne_self hn s₀).symm
  have hK' : K ≤ Fintype.card (SpinConfig n) := by rwa [card_spinConfig]
  rw [bruteForceHitProb_two_eq hcard hK', card_spinConfig]

/-! ### Boundary Values, Factorization, and Monotonicity of `p_K` (`paper.md:177`) -/

/-- Nonzero denominator components for `bruteForceProb N K` when `2 ≤ N`. -/
private lemma bruteForce_denom_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ≠ 0 ∧ (N : ℝ) - 1 ≠ 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact ⟨hN0, hN1⟩

/-- `p_0 = 0`. -/
@[simp]
theorem bruteForceProb_zero (N : ℕ) : bruteForceProb N 0 = 0 := by
  simp [bruteForceProb]

/-- Boundary identity (`paper.md:177`): `p_1 = 2 / N` for `N ≥ 2`. -/
theorem bruteForceProb_one {N : ℕ} (hN : 2 ≤ N) :
    bruteForceProb N 1 = 2 / (N : ℝ) := by
  obtain ⟨hN0, hN1⟩ := bruteForce_denom_ne_zero hN
  rw [bruteForceProb_eq]
  field_simp [hN0, hN1]
  ring

/-- Boundary identity (`paper.md:177`): `p_N = 1` for `N ≥ 2`. -/
theorem bruteForceProb_self {N : ℕ} (hN : 2 ≤ N) : bruteForceProb N N = 1 := by
  obtain ⟨hN0, hN1⟩ := bruteForce_denom_ne_zero hN
  rw [bruteForceProb_eq]
  field_simp [hN0, hN1]
  ring

/-- Pigeonhole boundary identity: `p_{N - 1} = 1` for `N ≥ 2` (sampling `N - 1` of `N` distinct
states must hit a `2`-element solution set). -/
theorem bruteForceProb_pred {N : ℕ} (hN : 2 ≤ N) : bruteForceProb N (N - 1) = 1 := by
  obtain ⟨hN0, hN1⟩ := bruteForce_denom_ne_zero hN
  rw [bruteForceProb_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  field_simp [hN0, hN1]
  ring

/-- Exact product factorization of the brute-force failure probability:
`1 - p_K = (1 - K / N) * (1 - K / (N - 1))`. -/
theorem one_sub_bruteForceProb {N K : ℕ} (hN : 2 ≤ N) :
    1 - bruteForceProb N K =
      (1 - (K : ℝ) / (N : ℝ)) * (1 - (K : ℝ) / ((N : ℝ) - 1)) := by
  obtain ⟨hN0, hN1⟩ := bruteForce_denom_ne_zero hN
  rw [bruteForceProb_eq]
  field_simp [hN0, hN1]
  ring

/-- For `2 ≤ N` and `K ≤ N`, `p_K ∈ [0, 1]`. -/
theorem bruteForceProb_mem_Icc {N K : ℕ} (hN : 2 ≤ N) (hK : K ≤ N) :
    0 ≤ bruteForceProb N K ∧ bruteForceProb N K ≤ 1 := by
  rw [← one_sub_choose_sub_two_div_eq_bruteForceProb hN hK]
  have hle : (N - 2).choose K ≤ N.choose K := Nat.choose_le_choose K (by omega)
  have hpos : (0 : ℝ) < (N.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hK)
  have hdiv0 : 0 ≤ ((N - 2).choose K : ℝ) / (N.choose K : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
  have hdiv1 : ((N - 2).choose K : ℝ) / (N.choose K : ℝ) ≤ 1 :=
    (div_le_one hpos).mpr (by exact_mod_cast hle)
  exact ⟨by linarith, by linarith⟩

/-- `p_K` is strictly increasing for `0 ≤ K₁ < K₂ ≤ N - 1`. -/
theorem bruteForceProb_strictMono {N K₁ K₂ : ℕ} (hN : 2 ≤ N) (h12 : K₁ < K₂) (h2 : K₂ ≤ N - 1) :
    bruteForceProb N K₁ < bruteForceProb N K₂ := by
  have hsub : bruteForceProb N K₂ - bruteForceProb N K₁ =
      ((K₂ : ℝ) - (K₁ : ℝ)) * (2 * (N : ℝ) - 1 - (K₁ : ℝ) - (K₂ : ℝ)) /
        ((N : ℝ) * ((N : ℝ) - 1)) := by
    obtain ⟨hN0, hN1⟩ := bruteForce_denom_ne_zero hN
    rw [bruteForceProb_eq, bruteForceProb_eq]
    field_simp [hN0, hN1]
    ring
  have hpos_den : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hpos1 : (0 : ℝ) < (K₂ : ℝ) - (K₁ : ℝ) := by
    have : (K₁ : ℝ) < (K₂ : ℝ) := by exact_mod_cast h12
    linarith
  have hpos2 : (0 : ℝ) < 2 * (N : ℝ) - 1 - (K₁ : ℝ) - (K₂ : ℝ) := by
    have h12' : K₁ + K₂ < 2 * N - 1 := by omega
    have hcast : ((K₁ + K₂ : ℕ) : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast h12'
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * N)] at hcast
    linarith
  have hdiff_pos : 0 < bruteForceProb N K₂ - bruteForceProb N K₁ := by
    rw [hsub]
    exact div_pos (mul_pos hpos1 hpos2) hpos_den
  linarith

/-! ### Suboptimality of Repeated Shorter Brute-Force Runs (`paper.md:190`) -/

/-- Strict Bernoulli inequality: for `m ≥ 2` and `-1 < a` with `a ≠ 0`,
`1 + m * a < (1 + a) ^ m`. -/
private theorem strict_bernoulli {a : ℝ} (ha : -1 < a) (hne : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    1 + (m : ℝ) * a < (1 + a) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero hne
    push_cast
    nlinarith
  | succ k hk ih =>
    have h1a : 0 < 1 + a := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero hne
    have hmul : (1 + (k : ℝ) * a) * (1 + a) < (1 + a) ^ k * (1 + a) :=
      mul_lt_mul_of_pos_right ih h1a
    rw [pow_succ]
    push_cast
    nlinarith

/-- **Section 4 theorem (`paper.md:190`)**: running `K / K'` independent shorter brute-force
trials of length `K'` is never advantageous over a single brute-force run of length `K`:
`1 - (1 - p_{K'})^(K / K') ≤ p_K` for all `2 ≤ N`, `K ≤ N`, `K' ∣ K`. -/
theorem repeated_bruteForce_le {N K K' : ℕ} (hN : 2 ≤ N)
    (hK : K ≤ N) (hdvd : K' ∣ K) :
    1 - (1 - bruteForceProb N K') ^ (K / K') ≤ bruteForceProb N K := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  have hK'K : K' ≤ K := Nat.le_of_dvd hKpos hdvd
  set m : ℕ := K / K'
  have hmK : m * K' = K := Nat.div_mul_cancel hdvd
  by_cases hKN : K = N
  · rcases hKN with rfl
    rw [bruteForceProb_self hN]
    have hmem := bruteForceProb_mem_Icc hN hK'K
    have hpow : 0 ≤ (1 - bruteForceProb K K') ^ m := pow_nonneg (by linarith [hmem.2]) m
    linarith
  · have hK_le : K ≤ N - 1 := by omega
    have hK'_le : K' ≤ N - 1 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have ha1 : -2 ≤ -((K' : ℝ) / (N : ℝ)) := by
      have : (K' : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : K' ≤ N))
      linarith
    have ha2 : -2 ≤ -((K' : ℝ) / ((N : ℝ) - 1)) := by
      have hcast : (K' : ℝ) ≤ (N : ℝ) - 1 := by
        have : (K' : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hK'_le
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
      have : (K' : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hN1_pos).mpr hcast
      linarith
    have hb1 : 1 - (K : ℝ) / (N : ℝ) ≤ (1 - (K' : ℝ) / (N : ℝ)) ^ m := by
      have h := one_add_mul_le_pow ha1 m
      have hmK_real : (m : ℝ) * (K' : ℝ) = (K : ℝ) := by exact_mod_cast hmK
      have hlhs : 1 + (m : ℝ) * -((K' : ℝ) / (N : ℝ)) = 1 - (K : ℝ) / (N : ℝ) := by
        rw [← hmK_real]; ring
      have hrhs : 1 + -((K' : ℝ) / (N : ℝ)) = 1 - (K' : ℝ) / (N : ℝ) := by ring
      rwa [hlhs, hrhs] at h
    have hb2 : 1 - (K : ℝ) / ((N : ℝ) - 1) ≤ (1 - (K' : ℝ) / ((N : ℝ) - 1)) ^ m := by
      have h := one_add_mul_le_pow ha2 m
      have hmK_real : (m : ℝ) * (K' : ℝ) = (K : ℝ) := by exact_mod_cast hmK
      have hlhs : 1 + (m : ℝ) * -((K' : ℝ) / ((N : ℝ) - 1)) =
          1 - (K : ℝ) / ((N : ℝ) - 1) := by
        rw [← hmK_real]; ring
      have hrhs : 1 + -((K' : ℝ) / ((N : ℝ) - 1)) = 1 - (K' : ℝ) / ((N : ℝ) - 1) := by ring
      rwa [hlhs, hrhs] at h
    have hnn1 : 0 ≤ 1 - (K : ℝ) / (N : ℝ) := by
      have : (K : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hK)
      linarith
    have hnn2 : 0 ≤ 1 - (K : ℝ) / ((N : ℝ) - 1) := by
      have hcast : (K : ℝ) ≤ (N : ℝ) - 1 := by
        have : (K : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hK_le
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
      have : (K : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hN1_pos).mpr hcast
      linarith
    have hprod : 1 - bruteForceProb N K ≤ (1 - bruteForceProb N K') ^ m := by
      rw [one_sub_bruteForceProb hN, one_sub_bruteForceProb hN, mul_pow]
      exact mul_le_mul hb1 hb2 hnn2 (le_trans hnn1 hb1)
    linarith

/-- Sharp strict suboptimality of repeated shorter brute-force runs (`paper.md:190`):
for `3 ≤ N` and `1 ≤ K' < K ≤ N` with `K' ∣ K`, `1 - (1 - p_{K'})^(K / K') < p_K`. -/
theorem repeated_bruteForce_lt {N K K' : ℕ} (hN : 3 ≤ N) (hK' : 1 ≤ K')
    (hK'K : K' < K) (hK : K ≤ N) (hdvd : K' ∣ K) :
    1 - (1 - bruteForceProb N K') ^ (K / K') < bruteForceProb N K := by
  set m : ℕ := K / K'
  have hmK : m * K' = K := Nat.div_mul_cancel hdvd
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
    · simp [h0] at hmK; omega
    · simp [h1] at hmK; omega
  have hK'_le2 : K' ≤ N - 2 := by
    have h2K' : 2 * K' ≤ N := by nlinarith
    omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpK'_lt_one : bruteForceProb N K' < 1 := by
    have h1 : 0 < 1 - (K' : ℝ) / (N : ℝ) := by
      have : (K' : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : K' < N)
      have : (K' : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr this
      linarith
    have h2 : 0 < 1 - (K' : ℝ) / ((N : ℝ) - 1) := by
      have hcast : (K' : ℝ) < (N : ℝ) - 1 := by
        have : (K' : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K' < N - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
      have : (K' : ℝ) / ((N : ℝ) - 1) < 1 := (div_lt_one hN1_pos).mpr hcast
      linarith
    have hpos : 0 < 1 - bruteForceProb N K' := by
      rw [one_sub_bruteForceProb hN2]
      exact mul_pos h1 h2
    linarith
  by_cases hKN1 : N - 1 ≤ K
  · have hpK : bruteForceProb N K = 1 := by
      have : K = N - 1 ∨ K = N := by omega
      rcases this with rfl | rfl
      · exact bruteForceProb_pred hN2
      · exact bruteForceProb_self hN2
    rw [hpK]
    have hpow_pos : 0 < (1 - bruteForceProb N K') ^ m := pow_pos (by linarith) m
    linarith
  · have hK_le2 : K ≤ N - 2 := by omega
    have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'
    have ha1_gt : -1 < -((K' : ℝ) / (N : ℝ)) := by
      have : (K' : ℝ) / (N : ℝ) < 1 :=
        (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : K' < N))
      linarith
    have ha2_gt : -1 < -((K' : ℝ) / ((N : ℝ) - 1)) := by
      have hcast : (K' : ℝ) < (N : ℝ) - 1 := by
        have : (K' : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K' < N - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
      have : (K' : ℝ) / ((N : ℝ) - 1) < 1 := (div_lt_one hN1_pos).mpr hcast
      linarith
    have ha1_ne : -((K' : ℝ) / (N : ℝ)) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (div_pos hK'_pos hN_pos))
    have ha2_ne : -((K' : ℝ) / ((N : ℝ) - 1)) ≠ 0 :=
      neg_ne_zero.mpr (ne_of_gt (div_pos hK'_pos hN1_pos))
    have hb1 : 1 - (K : ℝ) / (N : ℝ) < (1 - (K' : ℝ) / (N : ℝ)) ^ m := by
      have h := strict_bernoulli ha1_gt ha1_ne hm2
      have hmK_real : (m : ℝ) * (K' : ℝ) = (K : ℝ) := by exact_mod_cast hmK
      have hlhs : 1 + (m : ℝ) * -((K' : ℝ) / (N : ℝ)) = 1 - (K : ℝ) / (N : ℝ) := by
        rw [← hmK_real]; ring
      have hrhs : 1 + -((K' : ℝ) / (N : ℝ)) = 1 - (K' : ℝ) / (N : ℝ) := by ring
      rwa [hlhs, hrhs] at h
    have hb2 : 1 - (K : ℝ) / ((N : ℝ) - 1) < (1 - (K' : ℝ) / ((N : ℝ) - 1)) ^ m := by
      have h := strict_bernoulli ha2_gt ha2_ne hm2
      have hmK_real : (m : ℝ) * (K' : ℝ) = (K : ℝ) := by exact_mod_cast hmK
      have hlhs : 1 + (m : ℝ) * -((K' : ℝ) / ((N : ℝ) - 1)) =
          1 - (K : ℝ) / ((N : ℝ) - 1) := by
        rw [← hmK_real]; ring
      have hrhs : 1 + -((K' : ℝ) / ((N : ℝ) - 1)) = 1 - (K' : ℝ) / ((N : ℝ) - 1) := by ring
      rwa [hlhs, hrhs] at h
    have hpos1 : 0 < 1 - (K : ℝ) / (N : ℝ) := by
      have : (K : ℝ) / (N : ℝ) < 1 :=
        (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : K < N))
      linarith
    have hpos2 : 0 < 1 - (K : ℝ) / ((N : ℝ) - 1) := by
      have hcast : (K : ℝ) < (N : ℝ) - 1 := by
        have : (K : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K < N - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
      have : (K : ℝ) / ((N : ℝ) - 1) < 1 := (div_lt_one hN1_pos).mpr hcast
      linarith
    have hprod : 1 - bruteForceProb N K < (1 - bruteForceProb N K') ^ m := by
      rw [one_sub_bruteForceProb hN2, one_sub_bruteForceProb hN2, mul_pow]
      exact mul_lt_mul hb1 (le_of_lt hb2) hpos2 (le_of_lt (lt_trans hpos1 hb1))
    linarith

/-- Sharpness of `3 ≤ N` for strict suboptimality: at `N = 2`, `K' = 1`, `K = 2`, equality holds
(`1 - (1 - p_1)^2 = p_2 = 1`). -/
theorem repeated_bruteForce_eq_at_two :
    1 - (1 - bruteForceProb 2 1) ^ (2 / 1) = bruteForceProb 2 2 := by
  unfold bruteForceProb
  norm_num

/-! ### Generalization to Arbitrary Degeneracy `g` via Hypergeometric Measure -/

/-- Product representation of the hypergeometric zero-hit probability when `K ≤ N` and
`K + g ≤ N + 1`: `choose (N - g) K / choose N K = ∏ j ∈ range g, (1 - K / (N - j))`. -/
private theorem choose_sub_div_choose_eq_prod {N g K : ℕ} (hg : g ≤ N) (hK : K ≤ N)
    (hKg : K + g ≤ N + 1) :
    ((N - g).choose K : ℝ) / (N.choose K : ℝ) =
      ∏ j ∈ Finset.range g, (1 - (K : ℝ) / ((N - j : ℕ) : ℝ)) := by
  induction g with
  | zero =>
    simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hK))
  | succ g ih =>
    have hg' : g ≤ N := by omega
    have hKg' : K + g ≤ N + 1 := by omega
    have hKNg : K ≤ N - g := by omega
    have hNg1 : 1 ≤ N - g := by omega
    rw [Finset.prod_range_succ, ← ih hg' hKg']
    have hstep := mul_choose_pred_eq (M := N - g) (K := K) hNg1 hKNg
    have hsub : N - g - 1 = N - (g + 1) := by omega
    rw [hsub] at hstep
    have hcast :
        (((N - g : ℕ) : ℝ) * ((N - (g + 1)).choose K : ℝ)) =
          (((N - g : ℕ) : ℝ) - (K : ℝ)) * ((N - g).choose K : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hstep
      push_cast [Nat.cast_sub hKNg] at h
      exact h
    have hNg0 : ((N - g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hratio : ((N - (g + 1)).choose K : ℝ) =
        ((N - g).choose K : ℝ) * (1 - (K : ℝ) / ((N - g : ℕ) : ℝ)) := by
      field_simp [hNg0]
      linarith
    rw [hratio, mul_div_right_comm]

/-- Generalized Section 4 suboptimality theorem for any ground-state degeneracy `g ≤ N`:
repeated shorter without-replacement brute-force runs never beat a single run of length `K`. -/
theorem repeated_hypergeometric_hit_le {N g K K' : ℕ} (hg : g ≤ N)
    (hK : K ≤ N) (hdvd : K' ∣ K) :
    1 - (1 - (hypergeometricMeasure N g K').real (Set.Ici 1)) ^ (K / K') ≤
      (hypergeometricMeasure N g K).real (Set.Ici 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [Nat.zero_div, pow_zero, sub_self]
    exact ENNReal.toReal_nonneg
  have hK'K : K' ≤ K := Nat.le_of_dvd hKpos hdvd
  set m : ℕ := K / K'
  have hmK : m * K' = K := Nat.div_mul_cancel hdvd
  have hK'N : K' ≤ N := le_trans hK'K hK
  have hmiss : ∀ M : ℕ, M ≤ N →
      1 - (hypergeometricMeasure N g M).real (Set.Ici 1) =
        ((N - g).choose M : ℝ) / (N.choose M : ℝ) := by
    intro M hMN
    have : IsProbabilityMeasure (hypergeometricMeasure N g M) :=
      isProbabilityMeasure_hypergeometricMeasure hg hMN
    have hset : (Set.Ici (1 : ℕ)) = ({0} : Set ℕ)ᶜ := by
      ext k
      simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]
      omega
    rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0),
      hypergeometricMeasure_real_singleton hg 0, ite_eq_left (Nat.zero_le M),
      Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
    ring
  suffices h : 1 - (hypergeometricMeasure N g K).real (Set.Ici 1) ≤
      (1 - (hypergeometricMeasure N g K').real (Set.Ici 1)) ^ m by linarith
  rw [hmiss K hK, hmiss K' hK'N]
  by_cases hKg : K + g ≤ N + 1
  · have hK'g : K' + g ≤ N + 1 := by omega
    rw [choose_sub_div_choose_eq_prod hg hK hKg, choose_sub_div_choose_eq_prod hg hK'N hK'g,
      ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j hj
      have hjg : j < g := Finset.mem_range.mp hj
      have hpos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : (K : ℝ) ≤ ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ N - j)
      have : (K : ℝ) / ((N - j : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr hle
      linarith
    · intro j hj
      have hjg : j < g := Finset.mem_range.mp hj
      have hpos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK'le : (K' : ℝ) ≤ ((N - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K' ≤ N - j)
      have ha : -2 ≤ -((K' : ℝ) / ((N - j : ℕ) : ℝ)) := by
        have : (K' : ℝ) / ((N - j : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).mpr hK'le
        linarith
      have hb := one_add_mul_le_pow ha m
      have hmK_real : (m : ℝ) * (K' : ℝ) = (K : ℝ) := by exact_mod_cast hmK
      have hlhs : 1 + (m : ℝ) * -((K' : ℝ) / ((N - j : ℕ) : ℝ)) =
          1 - (K : ℝ) / ((N - j : ℕ) : ℝ) := by
        rw [← hmK_real]; ring
      have hrhs : 1 + -((K' : ℝ) / ((N - j : ℕ) : ℝ)) =
          1 - (K' : ℝ) / ((N - j : ℕ) : ℝ) := by ring
      rwa [hlhs, hrhs] at hb
  · have hlt : N - g < K := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) m

/-! ### Contrast Criterion for Multiple Shorter Annealing Runs (`paper.md:190`) -/

/-- General repetition-advantage criterion (`paper.md:190`): `m` independent repetitions with
single-run success probability `p_short` outperform a single run with success probability
`p_long` if and only if `(1 - p_short)^m < 1 - p_long`. -/
theorem repeated_runs_advantage_iff (p_short p_long : ℝ) (m : ℕ) :
    p_long < 1 - (1 - p_short) ^ m ↔ (1 - p_short) ^ m < 1 - p_long := by
  constructor <;> intro h <;> linarith

/-- When a shorter run achieves at least the same non-degenerate success probability `p ∈ (0, 1)`
as a longer run (`p_long ≤ p_short`), any `m ≥ 2` repetitions strictly improve success
probability (`paper.md:190`). -/
theorem repeated_runs_strict_advantage_of_le {p_short p_long : ℝ} {m : ℕ}
    (hp0 : 0 < p_short) (hp1 : p_short < 1) (hle : p_long ≤ p_short) (hm : 2 ≤ m) :
    p_long < 1 - (1 - p_short) ^ m := by
  have h1 : 0 < 1 - p_short := by linarith
  have h2 : 1 - p_short < 1 := by linarith
  have hpow : (1 - p_short) ^ m < (1 - p_short) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ h1 h2 (by omega)
  rw [pow_one] at hpow
  linarith

end Papers.arxiv_2104_14502
