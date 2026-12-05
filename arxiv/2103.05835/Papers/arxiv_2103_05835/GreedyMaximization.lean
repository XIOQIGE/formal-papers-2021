module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxiang He, Jiayuan Zeng, Shuting Liu,
   Guang Zhang, Xiaofei Qin, Xuedian Zhang, Lele Liu, "Generalized Opinion Dynamics Model for
   Social Trust Networks in Opinion Maximization", arXiv:2103.05835 (v1),
   https://arxiv.org/abs/2103.05835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05835.Model
public import PaperLib.Optimization.Combinatorial.FractionalKnapsack

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Opinion Maximization via Greedy Contribution Ranking

Formalization of Section 3 of Changxiang He et al., *Generalized Opinion Dynamics Model for
Social Trust Networks in Opinion Maximization* (`arXiv:2103.05835v1`,
`icme2021template.tex`, lines 319–384), proved under standard
Lean axioms:

1. **Signed opinion modification capacities (`signedOpinionCap`)**: directional coordinate slack
   `1 - s i` when `0 ≤ g i` and `s i + 1` when `g i < 0`, matching `cost = 1 - sign · s_i` on
   nonzero contribution coordinates and remaining nonnegative for `s i ∈ [-1, 1]`.
2. **Greedy internal opinion modification (`greedyOpinionMod`)**: reduction of the internal
   opinion maximization problem to the unit-weight value-guarded bounded fractional knapsack
   operator `Optimization.greedyFractionalKnapsack` ranked by `|contribIndex A α i|`, proving
   feasibility, critical-threshold complementary slackness (`exists_threshold_greedyOpinionMod`),
   global optimality over all feasible modifications (`overallOpinion_add_le_greedyOpinionMod`),
   and Nash-equilibrium expressed-opinion optimality (`sum_isNashEquilibrium_le_greedyOpinionMod`).
3. **Pairwise budget-exchange inequality (`greedyOpinionMod_exchange_ineq` and
   `exchangeOpinionMod`)**: both the scalar marginal-exchange bound and the explicit two-node
   budget-transfer perturbation shifting budget `v` from an intervened node `i` to another node `j`
   with `|g j| ≤ |g i|`.
4. **Signed network negative-contribution witness (`neg_contribIndex_signed_network_witness`)**:
   a concrete `Fin 3` loopless signed trust network with `0 < α i ≤ 1` in which distrust edges
   induce a strictly negative contribution index `contribIndex A α 2 = -1 / 2 < 0`, and
   `greedyOpinionMod` strictly increases `overallOpinion` while outperforming every nonnegative
   modification.

## Main declarations

- `Papers.«arxiv-2103.05835».signedOpinionCap`,
  `Papers.«arxiv-2103.05835».signedOpinionCap_def`,
  `Papers.«arxiv-2103.05835».signedOpinionCap_nonneg`
- `Papers.«arxiv-2103.05835».greedyOpinionMod`,
  `Papers.«arxiv-2103.05835».greedyOpinionMod_def`,
  `Papers.«arxiv-2103.05835».greedyOpinionMod_feasible`
- `Papers.«arxiv-2103.05835».exists_threshold_greedyOpinionMod`
- `Papers.«arxiv-2103.05835».contribIndex_dotProduct_le_greedyOpinionMod`,
  `Papers.«arxiv-2103.05835».overallOpinion_add_le_greedyOpinionMod`,
  `Papers.«arxiv-2103.05835».sum_isNashEquilibrium_le_greedyOpinionMod`
- `Papers.«arxiv-2103.05835».greedyOpinionMod_exchange_ineq`,
  `Papers.«arxiv-2103.05835».exchangeOpinionMod`,
  `Papers.«arxiv-2103.05835».dotProduct_exchangeOpinionMod_le`
- `Papers.«arxiv-2103.05835».neg_contribIndex_signed_network_witness`

## Source correspondence

- `icme2021template.tex:321-346` (Definitions 3–4): internal opinion maximization problem, affine
  decomposition `p(z*) = g s + g Δs`, and contribution index vector `g`.
- `icme2021template.tex:348-371` (Algorithm 1): directional capacity `1 - sign · s_i` and greedy
  allocation by nonincreasing `|g_i|`.
- `icme2021template.tex:373-384` (Theorem 3.1): global optimality of Algorithm 1 and pairwise
  budget-exchange proof argument.

## Formalization notes

- Formalization note on Algorithm 1 (`icme2021template.tex:360-368`): the pseudocode writes
  `sign = g_i / |g_i|` and loops `while μ > 0`, leaving implicit that each node is processed at
  most once, zero-contribution nodes (`g_i = 0`, where `g_i / |g_i|` is `0 / 0`) are skipped
  without wasting budget, and the scan terminates once all nonzero-contribution nodes are saturated
  even if residual budget remains. `greedyOpinionMod` formalizes this via `Real.sign` and the
  value-guarded canonical operator `Optimization.greedyFractionalKnapsack`.
-/

public section

namespace Papers.arxiv_2103_05835

open Matrix PaperLib

/-! ### Directional Opinion Capacities -/

section SignedOpinionCapacity

variable {V : Type*}

/-- Directional internal-opinion modification capacity at node `i`: allows increasing `s i` up to
`1` (`1 - s i`) when `0 ≤ g i`, and decreasing `s i` down to `-1` (`s i + 1`) when `g i < 0`. -/
noncomputable def signedOpinionCap (s g : V → ℝ) (i : V) : ℝ :=
  if 0 ≤ g i then 1 - s i else s i + 1

/-- Definitional unfolding of `signedOpinionCap`. -/
theorem signedOpinionCap_def (s g : V → ℝ) (i : V) :
    signedOpinionCap s g i = if 0 ≤ g i then 1 - s i else s i + 1 := by rfl

/-- Evaluation of `signedOpinionCap` when `0 ≤ g i`. -/
@[simp, grind =]
theorem signedOpinionCap_of_nonneg (s : V → ℝ) {g : V → ℝ} {i : V} (hg : 0 ≤ g i) :
    signedOpinionCap s g i = 1 - s i := by
  rw [signedOpinionCap_def, ite_eq_left_iff.mpr fun h ↦ absurd hg h]

/-- Evaluation of `signedOpinionCap` when `g i < 0`. -/
@[simp, grind =]
theorem signedOpinionCap_of_neg (s : V → ℝ) {g : V → ℝ} {i : V} (hg : g i < 0) :
    signedOpinionCap s g i = s i + 1 := by
  rw [signedOpinionCap_def, ite_eq_right_iff.mpr (not_le.mpr hg).elim]

/-- On nodes with nonzero contribution `g i ≠ 0`, `signedOpinionCap s g i` coincides with the
directional slack formula `1 - Real.sign (g i) * s i`. -/
theorem signedOpinionCap_eq_one_sub_sign_mul (s : V → ℝ) {g : V → ℝ} {i : V}
    (hg : g i ≠ 0) :
    signedOpinionCap s g i = 1 - Real.sign (g i) * s i := by
  rcases lt_trichotomy (g i) 0 with hlt | heq | hgt
  · rw [signedOpinionCap_of_neg s hlt, Real.sign_of_neg hlt]
    ring
  · exact absurd heq hg
  · rw [signedOpinionCap_of_nonneg s hgt.le, Real.sign_of_pos hgt]
    ring

/-- When `s i ∈ [-1, 1]`, the directional opinion capacity `signedOpinionCap s g i` is
nonnegative. -/
theorem signedOpinionCap_nonneg {s : V → ℝ} (g : V → ℝ) {i : V}
    (hs : s i ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ signedOpinionCap s g i := by
  rw [signedOpinionCap_def]
  split_ifs
  · linarith [hs.2]
  · linarith [hs.1]

/-- When `s i ∈ [-1, 1]`, the directional opinion capacity `signedOpinionCap s g i` is at most
`2`. -/
theorem signedOpinionCap_le_two {s : V → ℝ} (g : V → ℝ) {i : V}
    (hs : s i ∈ Set.Icc (-1 : ℝ) 1) :
    signedOpinionCap s g i ≤ 2 := by
  rw [signedOpinionCap_def]
  split_ifs
  · linarith [hs.1]
  · linarith [hs.2]

/-- Saturating node `i` by `Real.sign (g i) * signedOpinionCap s g i` when `g i ≠ 0` drives the
modified internal opinion `s i + Δs i` to the extreme boundary `Real.sign (g i) ∈ {-1, 1}`. -/
theorem add_sign_mul_signedOpinionCap (s : V → ℝ) {g : V → ℝ} {i : V} (hg : g i ≠ 0) :
    s i + Real.sign (g i) * signedOpinionCap s g i = Real.sign (g i) := by
  rcases lt_trichotomy (g i) 0 with hlt | heq | hgt
  · rw [signedOpinionCap_of_neg s hlt, Real.sign_of_neg hlt]
    ring
  · exact absurd heq hg
  · rw [signedOpinionCap_of_nonneg s hgt.le, Real.sign_of_pos hgt]
    ring

/-- Exact feasibility criterion for the internal opinion maximization problem: when `s ∈ [-1, 1]^V`,
a feasible modification `Δs` exists if and only if the budget `μ` is nonnegative. -/
theorem exists_isInternalOpinionFeasible_iff [Fintype V] {s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) (μ : ℝ) :
    (∃ Δs : V → ℝ, IsInternalOpinionFeasible s Δs μ) ↔ 0 ≤ μ := by
  constructor
  · rintro ⟨Δs, hfeas⟩
    obtain ⟨-, hsum⟩ := isInternalOpinionFeasible_iff.mp hfeas
    exact le_trans (Finset.sum_nonneg fun i _ ↦ abs_nonneg (Δs i)) hsum
  · intro hμ
    exact ⟨0, isInternalOpinionFeasible_zero hs hμ⟩

end SignedOpinionCapacity

/-! ### Greedy Opinion Modification, Threshold Slackness, and Optimality -/

section GreedyOpinionModification

private lemma mul_sign_self_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

private lemma greedyKnapsackAlloc_eq_zero_of_nonpos {ι : Type*} {v : ι → ℝ} (w u : ι → ℝ)
    (B : ℝ) (L : List ι) {a : ι} (hv : v a ≤ 0) :
    Optimization.greedyKnapsackAlloc v w u B L a = 0 := by
  induction L generalizing B with
  | nil => exact Optimization.greedyKnapsackAlloc_nil v w u B a
  | cons x rest ih =>
    rcases le_or_gt (v x) 0 with hvx | hvx
    · by_cases hax : a = x
      · subst hax
        exact Optimization.greedyKnapsackAlloc_cons_nonpos_self w u B rest hvx
      · rw [Optimization.greedyKnapsackAlloc_cons_nonpos_of_ne w u B rest hvx hax]
        exact ih B
    · have hax : a ≠ x := fun h ↦ not_lt_of_ge hv (h ▸ hvx)
      rw [Optimization.greedyKnapsackAlloc_cons_pos_of_ne w u B rest hvx hax]
      exact ih _

private lemma greedyFractionalKnapsack_eq_zero_of_nonpos {ι : Type*} (s : Finset ι)
    {v : ι → ℝ} (w u : ι → ℝ) (B : ℝ) {a : ι} (hv : v a ≤ 0) :
    Optimization.greedyFractionalKnapsack s v w u B a = 0 := by
  rw [Optimization.greedyFractionalKnapsack_def]
  exact greedyKnapsackAlloc_eq_zero_of_nonpos w u B _ hv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Greedy internal opinion modification ranking nodes in nonincreasing order of
`|contribIndex A α i|` via `Optimization.greedyFractionalKnapsack` with unit weights and
capacities `signedOpinionCap s (contribIndex A α)`, then signing each allocation by
`Real.sign (contribIndex A α i)`. -/
noncomputable def greedyOpinionMod (A : Matrix V V ℝ) (α s : V → ℝ) (μ : ℝ) : V → ℝ :=
  let g := contribIndex A α
  let b := Optimization.greedyFractionalKnapsack Finset.univ (fun i ↦ |g i|) (fun _ ↦ 1)
    (signedOpinionCap s g) μ
  fun i ↦ Real.sign (g i) * b i

/-- Definitional unfolding of `greedyOpinionMod`. -/
theorem greedyOpinionMod_def (A : Matrix V V ℝ) (α s : V → ℝ) (μ : ℝ) :
    greedyOpinionMod A α s μ =
      let g := contribIndex A α
      let b := Optimization.greedyFractionalKnapsack Finset.univ (fun i ↦ |g i|) (fun _ ↦ 1)
        (signedOpinionCap s g) μ
      fun i ↦ Real.sign (g i) * b i := by rfl

/-- Coordinatewise evaluation of `greedyOpinionMod`. -/
@[simp, grind =]
theorem greedyOpinionMod_apply (A : Matrix V V ℝ) (α s : V → ℝ) (μ : ℝ) (i : V) :
    greedyOpinionMod A α s μ i =
      Real.sign (contribIndex A α i) *
        Optimization.greedyFractionalKnapsack Finset.univ
          (fun j ↦ |contribIndex A α j|) (fun _ ↦ 1)
          (signedOpinionCap s (contribIndex A α)) μ i := by rfl

/-- Nodes with zero contribution index receive zero modification under `greedyOpinionMod`. -/
theorem greedyOpinionMod_apply_of_contribIndex_eq_zero {A : Matrix V V ℝ} {α : V → ℝ}
    (s : V → ℝ) (μ : ℝ) {i : V} (hg : contribIndex A α i = 0) :
    greedyOpinionMod A α s μ i = 0 := by
  rw [greedyOpinionMod_apply, hg, Real.sign_zero, zero_mul]

/-- When `s ∈ [-1, 1]^V` and `0 ≤ μ`, the magnitude `|greedyOpinionMod A α s μ i|` at every node
`i` equals the underlying fractional knapsack allocation (including at `contribIndex A α i = 0`,
where the value guard skips `i`). -/
theorem abs_greedyOpinionMod_apply (A : Matrix V V ℝ) (α : V → ℝ) {s : V → ℝ}
    (hs : ∀ j, s j ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) (i : V) :
    |greedyOpinionMod A α s μ i| =
      Optimization.greedyFractionalKnapsack Finset.univ
        (fun j ↦ |contribIndex A α j|) (fun _ ↦ 1)
        (signedOpinionCap s (contribIndex A α)) μ i := by
  set g := contribIndex A α
  set b := Optimization.greedyFractionalKnapsack Finset.univ (fun j ↦ |g j|) (fun _ ↦ 1)
    (signedOpinionCap s g) μ
  have hb_feas : Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1)
      (signedOpinionCap s g) μ b :=
    Optimization.greedyFractionalKnapsack_feasible
      (fun _ _ ↦ zero_lt_one) (fun j _ ↦ signedOpinionCap_nonneg g (hs j)) hμ
  have hbi_nn : 0 ≤ b i := hb_feas.nonneg (Finset.mem_univ i)
  rw [greedyOpinionMod_apply]
  change |Real.sign (g i) * b i| = b i
  rcases lt_trichotomy (g i) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, neg_one_mul, abs_neg, abs_of_nonneg hbi_nn]
  · have hb0 : b i = 0 :=
      greedyFractionalKnapsack_eq_zero_of_nonpos Finset.univ (fun _ ↦ 1)
        (signedOpinionCap s g) μ (by simp [heq])
    rw [heq, Real.sign_zero, zero_mul, abs_zero, hb0]
  · rw [Real.sign_of_pos hgt, one_mul, abs_of_nonneg hbi_nn]

/-- Pointwise contribution benefit `g_i * Δs*_i = |g_i| * b_i` for `greedyOpinionMod`. -/
theorem contribIndex_mul_greedyOpinionMod_apply (A : Matrix V V ℝ) (α s : V → ℝ) (μ : ℝ)
    (i : V) :
    contribIndex A α i * greedyOpinionMod A α s μ i =
      |contribIndex A α i| *
        Optimization.greedyFractionalKnapsack Finset.univ
          (fun j ↦ |contribIndex A α j|) (fun _ ↦ 1)
          (signedOpinionCap s (contribIndex A α)) μ i := by
  rw [greedyOpinionMod_apply, ← mul_assoc, mul_sign_self_eq_abs]

/-- Feasibility of `greedyOpinionMod`: for internal opinions `s i ∈ [-1, 1]` and budget `0 ≤ μ`,
`greedyOpinionMod A α s μ` satisfies `-1 ≤ s i + Δs i ≤ 1` for all `i` and `∑ i, |Δs i| ≤ μ`. -/
theorem greedyOpinionMod_feasible (A : Matrix V V ℝ) (α : V → ℝ) {s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsInternalOpinionFeasible s (greedyOpinionMod A α s μ) μ := by
  set g := contribIndex A α
  set b := Optimization.greedyFractionalKnapsack Finset.univ (fun j ↦ |g j|) (fun _ ↦ 1)
    (signedOpinionCap s g) μ
  have hb_feas : Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1)
      (signedOpinionCap s g) μ b :=
    Optimization.greedyFractionalKnapsack_feasible
      (fun _ _ ↦ zero_lt_one) (fun j _ ↦ signedOpinionCap_nonneg g (hs j)) hμ
  rw [isInternalOpinionFeasible_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hbi_nn : 0 ≤ b i := hb_feas.nonneg (Finset.mem_univ i)
    have hbi_le : b i ≤ signedOpinionCap s g i := hb_feas.le_cap (Finset.mem_univ i)
    have hsi := hs i
    rw [greedyOpinionMod_apply]
    change s i + Real.sign (g i) * b i ∈ Set.Icc (-1 : ℝ) 1
    rcases lt_trichotomy (g i) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt]
      rw [signedOpinionCap_of_neg s hlt] at hbi_le
      exact ⟨by linarith [hsi.1], by linarith [hsi.2]⟩
    · rw [heq, Real.sign_zero, zero_mul, add_zero]
      exact hsi
    · rw [Real.sign_of_pos hgt]
      rw [signedOpinionCap_of_nonneg s hgt.le] at hbi_le
      exact ⟨by linarith [hsi.1], by linarith [hsi.2]⟩
  · have hsum_eq : ∑ i : V, |greedyOpinionMod A α s μ i| = ∑ i : V, 1 * b i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_mul]
      exact abs_greedyOpinionMod_apply A α hs hμ i
    rw [hsum_eq]
    exact hb_feas.budget_le

/-- Critical marginal contribution threshold characterization of `greedyOpinionMod`: for
`s ∈ [-1, 1]^V` and `0 ≤ μ`, there exists a threshold `τ ≥ 0` (either `0` or `|contribIndex A α i|`
for some node with nonzero contribution) satisfying budget complementary slackness
`τ * (μ - ∑ i, |greedyOpinionMod A α s μ i|) = 0`, boundary saturation on nodes with
`τ < |contribIndex A α i|`, and zero modification on nodes with `|contribIndex A α i| < τ`. -/
theorem exists_threshold_greedyOpinionMod (A : Matrix V V ℝ) (α : V → ℝ) {s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      (τ = 0 ∨ ∃ i : V, contribIndex A α i ≠ 0 ∧ τ = |contribIndex A α i|) ∧
      τ * (μ - ∑ i : V, |greedyOpinionMod A α s μ i|) = 0 ∧
      (∀ i : V, τ < |contribIndex A α i| →
        |greedyOpinionMod A α s μ i| = signedOpinionCap s (contribIndex A α) i ∧
        s i + greedyOpinionMod A α s μ i = Real.sign (contribIndex A α i)) ∧
      (∀ i : V, |contribIndex A α i| < τ → greedyOpinionMod A α s μ i = 0) := by
  set g := contribIndex A α
  set v : V → ℝ := fun i ↦ |g i|
  set w : V → ℝ := fun _ ↦ 1
  set u : V → ℝ := signedOpinionCap s g
  set L : List V := Optimization.knapsackSortedList Finset.univ v w
  obtain ⟨τ, hτ0, hτsrc, hslack, hhi, hlo⟩ :=
    Optimization.exists_threshold_greedyKnapsackAlloc (u := u)
      (Optimization.knapsackSortedList_nodup Finset.univ v w)
      (fun _ ↦ Optimization.mem_knapsackSortedList)
      (fun _ _ ↦ zero_lt_one)
      (fun i _ ↦ signedOpinionCap_nonneg g (hs i))
      hμ
      (Optimization.pairwise_knapsackSortedList Finset.univ v w)
  refine ⟨τ, hτ0, ?_, ?_, ?_, ?_⟩
  · rcases hτsrc with rfl | ⟨i, _, hvi, hτi⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨i, abs_pos.mp hvi, ?_⟩
      simpa [v, w] using hτi
  · have hsum : ∑ i : V, |greedyOpinionMod A α s μ i| =
        ∑ i : V, w i * Optimization.greedyKnapsackAlloc v w u μ L i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_greedyOpinionMod_apply A α hs hμ i, Optimization.greedyFractionalKnapsack_def]
      dsimp only [g, v, w, u, L]
      rw [one_mul]
    rw [hsum]
    exact hslack
  · intro i hlt
    have hlt' : τ < v i / w i := by simpa [v, w] using hlt
    have hbi : Optimization.greedyFractionalKnapsack Finset.univ v w u μ i = u i := by
      rw [Optimization.greedyFractionalKnapsack_def]
      exact hhi i (Finset.mem_univ i) hlt'
    have hgi_ne : g i ≠ 0 := abs_pos.mp (lt_of_le_of_lt hτ0 hlt)
    refine ⟨?_, ?_⟩
    · rw [abs_greedyOpinionMod_apply A α hs hμ i]
      exact hbi
    · rw [greedyOpinionMod_apply]
      change s i + Real.sign (g i) *
        Optimization.greedyFractionalKnapsack Finset.univ v w u μ i = Real.sign (g i)
      rw [hbi]
      exact add_sign_mul_signedOpinionCap s hgi_ne
  · intro i hlt
    have hlt' : v i / w i < τ := by simpa [v, w] using hlt
    have hbi : Optimization.greedyFractionalKnapsack Finset.univ v w u μ i = 0 := by
      rw [Optimization.greedyFractionalKnapsack_def]
      exact hlo i (Finset.mem_univ i) hlt'
    rw [greedyOpinionMod_apply]
    change Real.sign (g i) * Optimization.greedyFractionalKnapsack Finset.univ v w u μ i = 0
    rw [hbi, mul_zero]

/-- Contribution-benefit optimality of `greedyOpinionMod`: for `s ∈ [-1, 1]^V`, `0 ≤ μ`, and any
feasible modification `Δs`, `contribIndex A α ⬝ᵥ Δs ≤ contribIndex A α ⬝ᵥ greedyOpinionMod A α s μ`.
-/
theorem contribIndex_dotProduct_le_greedyOpinionMod {A : Matrix V V ℝ} {α s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ)
    {Δs : V → ℝ} (hfeas : IsInternalOpinionFeasible s Δs μ) :
    contribIndex A α ⬝ᵥ Δs ≤ contribIndex A α ⬝ᵥ greedyOpinionMod A α s μ := by
  obtain ⟨hfeas_box, hfeas_bud⟩ := isInternalOpinionFeasible_iff.mp hfeas
  set g := contribIndex A α
  let b' : V → ℝ := fun i ↦ if 0 ≤ g i then max 0 (Δs i) else max 0 (-Δs i)
  have hb'_feas : Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1)
      (signedOpinionCap s g) μ b' := by
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · dsimp [b']
      split_ifs with hgi
      · refine ⟨le_max_left _ _, max_le (signedOpinionCap_nonneg g (hs i)) ?_⟩
        rw [signedOpinionCap_of_nonneg s hgi]
        linarith [(hfeas_box i).2]
      · have hlt : g i < 0 := not_le.mp hgi
        refine ⟨le_max_left _ _, max_le (signedOpinionCap_nonneg g (hs i)) ?_⟩
        rw [signedOpinionCap_of_neg s hlt]
        linarith [(hfeas_box i).1]
    · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hfeas_bud
      rw [one_mul]
      dsimp [b']
      split_ifs
      · exact max_le (abs_nonneg _) (le_abs_self _)
      · exact max_le (abs_nonneg _) (neg_le_abs _)
  have hdom : ∑ i : V, g i * Δs i ≤ ∑ i : V, |g i| * b' i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp [b']
    split_ifs with hgi
    · rw [abs_of_nonneg hgi]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hgi
    · have hlt : g i < 0 := not_le.mp hgi
      rw [abs_of_neg hlt]
      have hle : -Δs i ≤ max 0 (-Δs i) := le_max_right _ _
      nlinarith
  have hknap := Optimization.sum_mul_le_greedyFractionalKnapsack
    (v := fun i ↦ |g i|)
    (fun _ _ ↦ zero_lt_one)
    (fun i _ ↦ signedOpinionCap_nonneg g (hs i))
    hμ hb'_feas
  have hrhs : ∑ i : V, |g i| * Optimization.greedyFractionalKnapsack Finset.univ
      (fun j ↦ |g j|) (fun _ ↦ 1) (signedOpinionCap s g) μ i =
      g ⬝ᵥ greedyOpinionMod A α s μ := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (contribIndex_mul_greedyOpinionMod_apply A α s μ i).symm
  have hlhs : g ⬝ᵥ Δs = ∑ i : V, g i * Δs i := rfl
  linarith

/-- Global optimality of `greedyOpinionMod` for the internal opinion maximization problem: under
`s ∈ [-1, 1]^V` and `0 ≤ μ`, `greedyOpinionMod A α s μ` maximizes `overallOpinion A α (s + Δs)`
over all feasible internal opinion modifications `Δs`. -/
theorem overallOpinion_add_le_greedyOpinionMod {A : Matrix V V ℝ} {α s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ)
    {Δs : V → ℝ} (hfeas : IsInternalOpinionFeasible s Δs μ) :
    overallOpinion A α (s + Δs) ≤
      overallOpinion A α (s + greedyOpinionMod A α s μ) := by
  rw [overallOpinion_add_eq_add_dotProduct, overallOpinion_add_eq_add_dotProduct]
  linarith [contribIndex_dotProduct_le_greedyOpinionMod (A := A) (α := α) hs hμ hfeas]

/-- Under `0 < α i ≤ 1`, `s ∈ [-1, 1]^V`, and `0 ≤ μ`, the Nash-equilibrium expressed opinion
vector after applying `greedyOpinionMod A α s μ` remains inside `[-1, 1]^V`. -/
theorem godmEqOpinion_add_greedyOpinionMod_mem_Icc (A : Matrix V V ℝ) {α : V → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i ≤ 1) {s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) (i : V) :
    godmEqOpinion A α (s + greedyOpinionMod A α s μ) i ∈ Set.Icc (-1 : ℝ) 1 :=
  godmEqOpinion_mem_Icc hα
    (isInternalOpinionFeasible_iff.mp (greedyOpinionMod_feasible A α hs hμ)).1 i

/-- Game-theoretic Nash-equilibrium optimality of `greedyOpinionMod`: on a loopless social trust
network with `0 < α i ≤ 1`, `s ∈ [-1, 1]^V`, and `0 ≤ μ`, `s + greedyOpinionMod A α s μ` admits a
unique GODM Nash equilibrium `zStar` (with coordinates in `[-1, 1]`), and for every feasible
modification `Δs` and Nash equilibrium `z` for `s + Δs`, `∑ i, z i ≤ ∑ i, zStar i`. -/
theorem sum_isNashEquilibrium_le_greedyOpinionMod {A : Matrix V V ℝ}
    (hloop : (trustDigraph A).IsLoopless) {α : V → ℝ} (hα : ∀ i, 0 < α i ∧ α i ≤ 1)
    {s : V → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ)
    {Δs z : V → ℝ} (hfeas : IsInternalOpinionFeasible s Δs μ)
    (hz : GameTheory.IsNashEquilibrium (fun i w ↦ -godmCost A α (s + Δs) i w) z) :
    ∃! zStar : V → ℝ,
      GameTheory.IsNashEquilibrium
        (fun i w ↦ -godmCost A α (s + greedyOpinionMod A α s μ) i w) zStar ∧
      (∀ i, zStar i ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∑ i : V, z i ≤ ∑ i : V, zStar i := by
  have hz_eq : z = godmEqOpinion A α (s + Δs) :=
    (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα (s + Δs) z).mp hz
  set zStar := godmEqOpinion A α (s + greedyOpinionMod A α s μ)
  have hzStar_ne : GameTheory.IsNashEquilibrium
      (fun i w ↦ -godmCost A α (s + greedyOpinionMod A α s μ) i w) zStar :=
    (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα _ zStar).mpr rfl
  have hzStar_mem : ∀ i, zStar i ∈ Set.Icc (-1 : ℝ) 1 :=
    godmEqOpinion_add_greedyOpinionMod_mem_Icc A hα hs hμ
  have hsum_le : ∑ i : V, z i ≤ ∑ i : V, zStar i := by
    rw [hz_eq, ← overallOpinion_def, ← overallOpinion_def]
    exact overallOpinion_add_le_greedyOpinionMod hs hμ hfeas
  refine ⟨zStar, ⟨hzStar_ne, hzStar_mem, hsum_le⟩, fun y hy ↦ ?_⟩
  exact (isNashEquilibrium_iff_eq_godmEqOpinion hloop hα _ y).mp hy.1

/-- Minimization duality for internal opinion modifications: under `s ∈ [-1, 1]^V` and `0 ≤ μ`,
`-greedyOpinionMod A α (-s) μ` is feasible for `s` and minimizes `overallOpinion A α (s + Δs)`
over all feasible modifications `Δs`. -/
theorem greedyOpinionMod_neg_le_overallOpinion_add {A : Matrix V V ℝ} {α s : V → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ)
    {Δs : V → ℝ} (hfeas : IsInternalOpinionFeasible s Δs μ) :
    IsInternalOpinionFeasible s (-greedyOpinionMod A α (-s) μ) μ ∧
      overallOpinion A α (s + -greedyOpinionMod A α (-s) μ) ≤
        overallOpinion A α (s + Δs) := by
  obtain ⟨hfeas_box, hfeas_bud⟩ := isInternalOpinionFeasible_iff.mp hfeas
  have hns : ∀ i, (-s) i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    simp only [Pi.neg_apply]
    exact ⟨by linarith [(hs i).2], by linarith [(hs i).1]⟩
  obtain ⟨hnopt_box, hnopt_bud⟩ :=
    isInternalOpinionFeasible_iff.mp (greedyOpinionMod_feasible A α hns hμ)
  have hfeas_neg_opt : IsInternalOpinionFeasible s (-greedyOpinionMod A α (-s) μ) μ := by
    rw [isInternalOpinionFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hnopt_box i
      simp only [Pi.neg_apply] at hi ⊢
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · simpa only [Pi.neg_apply, abs_neg] using hnopt_bud
  have hnfeas_Δs : IsInternalOpinionFeasible (-s) (-Δs) μ := by
    rw [isInternalOpinionFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hfeas_box i
      simp only [Pi.neg_apply]
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · simpa only [Pi.neg_apply, abs_neg] using hfeas_bud
  have hmax := overallOpinion_add_le_greedyOpinionMod (A := A) (α := α) hns hμ hnfeas_Δs
  have hneg1 : overallOpinion A α (-s + -Δs) = -overallOpinion A α (s + Δs) := by
    have hv1 : -s + -Δs = -(s + Δs) := by
      ext x
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    rw [hv1, overallOpinion_neg]
  have hneg2 : overallOpinion A α (-s + greedyOpinionMod A α (-s) μ) =
      -overallOpinion A α (s + -greedyOpinionMod A α (-s) μ) := by
    have hv2 : -s + greedyOpinionMod A α (-s) μ = -(s + -greedyOpinionMod A α (-s) μ) := by
      ext x
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    rw [hv2, overallOpinion_neg]
  exact ⟨hfeas_neg_opt, by linarith⟩

end GreedyOpinionModification

/-! ### Pairwise Budget-Exchange Inequality and Two-Node Transfer Perturbation -/

section PairwiseExchange

/-- Pairwise marginal-exchange inequality: when `|g j| ≤ |g i|` and `0 ≤ v`, shifting budget `v`
from node `i` to node `j` cannot strictly increase the linear objective `g ⬝ᵥ Δs`. -/
theorem greedyOpinionMod_exchange_ineq {V : Type*} [Fintype V] (g Δs : V → ℝ) {i j : V}
    (hg : |g j| ≤ |g i|) {v : ℝ} (hv : 0 ≤ v) :
    g ⬝ᵥ Δs + (|g j| - |g i|) * v ≤ g ⬝ᵥ Δs := by
  have hdiff : |g j| - |g i| ≤ 0 := sub_nonpos.mpr hg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hdiff hv]

/-- Two-node budget-transfer perturbation from an intervened node `i` to another node `j`: shrinks
`Δs i` toward `0` by `v` (`Δs i - v` when `Δs i > 0`, `Δs i + v` when `Δs i < 0`) and modifies
`Δs j` by `Real.sign (g j) * v`. -/
noncomputable def exchangeOpinionMod {V : Type*} [DecidableEq V]
    (g Δs : V → ℝ) (i j : V) (v : ℝ) : V → ℝ :=
  fun k ↦
    if k = i then Δs i - Real.sign (Δs i) * v
    else if k = j then Δs j + Real.sign (g j) * v
    else Δs k

/-- Definitional unfolding of `exchangeOpinionMod`. -/
theorem exchangeOpinionMod_def {V : Type*} [DecidableEq V]
    (g Δs : V → ℝ) (i j : V) (v : ℝ) :
    exchangeOpinionMod g Δs i j v =
      fun k ↦
        if k = i then Δs i - Real.sign (Δs i) * v
        else if k = j then Δs j + Real.sign (g j) * v
        else Δs k := by rfl

/-- Coordinate evaluation of `exchangeOpinionMod`. -/
@[simp, grind =]
theorem exchangeOpinionMod_apply {V : Type*} [DecidableEq V]
    (g Δs : V → ℝ) (i j : V) (v : ℝ) (k : V) :
    exchangeOpinionMod g Δs i j v k =
      if k = i then Δs i - Real.sign (Δs i) * v
      else if k = j then Δs j + Real.sign (g j) * v
      else Δs k := by rfl

/-- When `0 < Δs i`, `exchangeOpinionMod` adjusts coordinate `i` to `Δs i - v`. -/
theorem exchangeOpinionMod_apply_first_of_pos {V : Type*} [DecidableEq V]
    (g : V → ℝ) {Δs : V → ℝ} {i : V} (j : V) (v : ℝ) (hpos : 0 < Δs i) :
    exchangeOpinionMod g Δs i j v i = Δs i - v := by
  simp [Real.sign_of_pos hpos]

/-- When `Δs i < 0`, `exchangeOpinionMod` adjusts coordinate `i` to `Δs i + v`. -/
theorem exchangeOpinionMod_apply_first_of_neg {V : Type*} [DecidableEq V]
    (g : V → ℝ) {Δs : V → ℝ} {i : V} (j : V) (v : ℝ) (hneg : Δs i < 0) :
    exchangeOpinionMod g Δs i j v i = Δs i + v := by
  simp [Real.sign_of_neg hneg]

/-- Budget preservation of `exchangeOpinionMod`: for distinct nodes `i ≠ j` and `0 ≤ v ≤ |Δs i|`,
the `ℓ₁` norm of `exchangeOpinionMod g Δs i j v` does not exceed `∑ k, |Δs k|`. -/
theorem sum_abs_exchangeOpinionMod_le {V : Type*} [Fintype V] [DecidableEq V]
    (g Δs : V → ℝ) {i j : V} (hij : i ≠ j) {v : ℝ} (hv0 : 0 ≤ v) (hvi : v ≤ |Δs i|) :
    ∑ k : V, |exchangeOpinionMod g Δs i j v k| ≤ ∑ k : V, |Δs k| := by
  have habs_i : |Δs i - Real.sign (Δs i) * v| = |Δs i| - v := by
    rcases lt_trichotomy (Δs i) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt]
      rw [abs_of_neg hlt] at hvi ⊢
      rw [show Δs i - -1 * v = Δs i + v by ring, abs_of_nonpos (by linarith)]
      ring
    · have hv_zero : v = 0 := le_antisymm (by simpa [heq] using hvi) hv0
      simp [heq, hv_zero]
    · rw [Real.sign_of_pos hgt]
      rw [abs_of_pos hgt] at hvi ⊢
      rw [one_mul, abs_of_nonneg (by linarith)]
  have habs_j : |Δs j + Real.sign (g j) * v| ≤ |Δs j| + v := by
    have hsgn : |Real.sign (g j)| ≤ 1 := by
      rcases Real.sign_apply_eq (g j) with h | h | h <;> rw [h] <;> norm_num
    calc
      |Δs j + Real.sign (g j) * v| ≤ |Δs j| + |Real.sign (g j) * v| := abs_add_le _ _
      _ = |Δs j| + |Real.sign (g j)| * v := by rw [abs_mul, abs_of_nonneg hv0]
      _ ≤ |Δs j| + 1 * v := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsgn hv0)
      _ = |Δs j| + v := by ring
  have hji : j ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |exchangeOpinionMod g Δs i j v k|)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ |exchangeOpinionMod g Δs i j v k|) hji,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ |Δs k|) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ |Δs k|) hji]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |exchangeOpinionMod g Δs i j v k| =
      ∑ k ∈ (Finset.univ.erase i).erase j, |Δs k| := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    simp [hki, hkj]
  rw [hrest, exchangeOpinionMod_apply g Δs i j v i, exchangeOpinionMod_apply g Δs i j v j,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, habs_i]
  linarith

/-- Exact objective change under `exchangeOpinionMod`: when `i ≠ j` and `Δs i` is strictly aligned
with `g i` (`0 < g i * Δs i`), transferring budget `v` from `i` to `j` changes the benefit by
`(|g j| - |g i|) * v`. -/
theorem dotProduct_exchangeOpinionMod {V : Type*} [Fintype V] [DecidableEq V]
    (g Δs : V → ℝ) {i j : V} (hij : i ≠ j) (halign : 0 < g i * Δs i) (v : ℝ) :
    g ⬝ᵥ exchangeOpinionMod g Δs i j v = g ⬝ᵥ Δs + (|g j| - |g i|) * v := by
  have hsgn_eq : Real.sign (Δs i) = Real.sign (g i) := by
    rcases lt_trichotomy (g i) 0 with hlt | heq | hgt
    · have hΔ_neg : Δs i < 0 := by nlinarith
      rw [Real.sign_of_neg hΔ_neg, Real.sign_of_neg hlt]
    · rw [heq, zero_mul] at halign
      exact absurd halign (lt_irrefl 0)
    · have hΔ_pos : 0 < Δs i := by nlinarith
      rw [Real.sign_of_pos hΔ_pos, Real.sign_of_pos hgt]
  have hji : j ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  simp only [dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ g k * exchangeOpinionMod g Δs i j v k)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i)
      (fun k ↦ g k * exchangeOpinionMod g Δs i j v k) hji,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ g k * Δs k) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ g k * Δs k) hji]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, g k * exchangeOpinionMod g Δs i j v k =
      ∑ k ∈ (Finset.univ.erase i).erase j, g k * Δs k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    simp [hki, hkj]
  rw [hrest, exchangeOpinionMod_apply g Δs i j v i, exchangeOpinionMod_apply g Δs i j v j,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hsgn_eq]
  have hgi : g i * (Δs i - Real.sign (g i) * v) = g i * Δs i - |g i| * v := by
    calc
      g i * (Δs i - Real.sign (g i) * v) = g i * Δs i - (g i * Real.sign (g i)) * v := by ring
      _ = g i * Δs i - |g i| * v := by rw [mul_sign_self_eq_abs]
  have hgj : g j * (Δs j + Real.sign (g j) * v) = g j * Δs j + |g j| * v := by
    calc
      g j * (Δs j + Real.sign (g j) * v) = g j * Δs j + (g j * Real.sign (g j)) * v := by ring
      _ = g j * Δs j + |g j| * v := by rw [mul_sign_self_eq_abs]
  rw [hgi, hgj]
  ring

/-- Vector-level exchange optimality step: if `i ≠ j`, `0 < g i * Δs i`, `|g j| ≤ |g i|`, and
`0 ≤ v`, then transferring budget `v` from `i` to `j` via `exchangeOpinionMod` cannot exceed the
benefit `g ⬝ᵥ Δs`. -/
theorem dotProduct_exchangeOpinionMod_le {V : Type*} [Fintype V] [DecidableEq V]
    (g Δs : V → ℝ) {i j : V} (hij : i ≠ j) (halign : 0 < g i * Δs i)
    (hg : |g j| ≤ |g i|) {v : ℝ} (hv : 0 ≤ v) :
    g ⬝ᵥ exchangeOpinionMod g Δs i j v ≤ g ⬝ᵥ Δs := by
  rw [dotProduct_exchangeOpinionMod g Δs hij halign v]
  exact greedyOpinionMod_exchange_ineq g Δs hg hv

end PairwiseExchange

/-! ### Signed Trust Network Witness with Negative Contribution Index -/

section SignedNetworkWitness

/-- Concrete `Fin 3` loopless signed trust network (`A 0 1 = 1`, `A 0 2 = -1`, `A 1 2 = -1`, all
other entries `0`) with confidence vector `α = ![1 / 2, 1 / 8, 1 / 2]`, neutral initial opinions
`s = 0`, and budget `μ = 3 / 2`: distrust toward node `2` makes `contribIndex A α = ![1 / 3, 1 / 6,
-1 / 2]` strictly negative at node `2`, and `greedyOpinionMod` assigns `![1 / 2, 0, -1]` to achieve
`overallOpinion = 2 / 3 > 0`, strictly improving over `s` and strictly outperforming every feasible
nonnegative modification `Δs ≥ 0`. -/
theorem neg_contribIndex_signed_network_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if (i = 0 ∨ i = 1) ∧ j = 2 then -1
      else 0
    let α : Fin 3 → ℝ := ![1 / 2, 1 / 8, 1 / 2]
    let s : Fin 3 → ℝ := 0
    (trustDigraph A).IsLoopless ∧
      (∀ i : Fin 3, 0 < α i ∧ α i ≤ 1) ∧
      contribIndex A α = ![1 / 3, 1 / 6, -1 / 2] ∧
      contribIndex A α 2 < 0 ∧
      greedyOpinionMod A α s (3 / 2) = ![1 / 2, 0, -1] ∧
      overallOpinion A α s <
        overallOpinion A α (s + greedyOpinionMod A α s (3 / 2)) ∧
      (∀ Δs : Fin 3 → ℝ, IsInternalOpinionFeasible s Δs (3 / 2) → (∀ i, 0 ≤ Δs i) →
        overallOpinion A α (s + Δs) <
          overallOpinion A α (s + greedyOpinionMod A α s (3 / 2))) := by
  intro A α s
  have hloop : (trustDigraph A).IsLoopless := by
    rw [isLoopless_trustDigraph_iff]
    intro i
    fin_cases i <;> simp [A]
  have hα : ∀ i : Fin 3, 0 < α i ∧ α i ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num [α]
  let Minv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 / 3
    | 0, 1 => 1 / 3
    | 0, 2 => -5 / 4
    | 1, 1 => 1
    | 1, 2 => -7 / 4
    | 2, 2 => 2
    | _, _ => 0
  have hmul : Minv * godmMatrix A α = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Minv, A, α, Matrix.mul_apply, Fin.sum_univ_three, godmMatrix_apply] <;>
      norm_num
  have hinv_eq : (godmMatrix A α)⁻¹ = Minv := by
    have hdet : IsUnit (godmMatrix A α).det :=
      (isUnit_iff_isUnit_det _).mp (godmMatrix_isUnit A hα)
    calc
      (godmMatrix A α)⁻¹ = 1 * (godmMatrix A α)⁻¹ := (Matrix.one_mul _).symm
      _ = (Minv * godmMatrix A α) * (godmMatrix A α)⁻¹ := by rw [hmul]
      _ = Minv * (godmMatrix A α * (godmMatrix A α)⁻¹) := Matrix.mul_assoc _ _ _
      _ = Minv * 1 := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = Minv := Matrix.mul_one _
  have hg_eq : contribIndex A α = ![1 / 3, 1 / 6, -1 / 2] := by
    ext i
    rw [contribIndex_def, hinv_eq]
    fin_cases i <;>
      simp [Minv, α, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hg2_neg : contribIndex A α 2 < 0 := by
    rw [hg_eq]
    norm_num
  have hs_mem : ∀ i : Fin 3, s i ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦
    ⟨by norm_num [s], by norm_num [s]⟩
  have hcap : signedOpinionCap s (contribIndex A α) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> simp [signedOpinionCap_def, hg_eq, s]
  set b := Optimization.greedyFractionalKnapsack Finset.univ
    (fun i : Fin 3 ↦ |contribIndex A α i|) (fun _ ↦ 1)
    (signedOpinionCap s (contribIndex A α)) (3 / 2)
  have hb_feas : Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1)
      (signedOpinionCap s (contribIndex A α)) (3 / 2) b :=
    Optimization.greedyFractionalKnapsack_feasible
      (fun _ _ ↦ zero_lt_one)
      (fun i _ ↦ signedOpinionCap_nonneg _ (hs_mem i))
      (by norm_num)
  let b₀ : Fin 3 → ℝ := ![1 / 2, 0, 1]
  have hb₀_feas : Optimization.IsFracKnapsackFeasible Finset.univ (fun _ ↦ 1)
      (signedOpinionCap s (contribIndex A α)) (3 / 2) b₀ := by
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · rw [hcap]
      fin_cases i <;> norm_num [b₀]
    · rw [Fin.sum_univ_three]
      norm_num [b₀]
  have hb_opt : ∑ a : Fin 3, |contribIndex A α a| * b₀ a ≤
      ∑ a : Fin 3, |contribIndex A α a| * b a :=
    Optimization.sum_mul_le_greedyFractionalKnapsack
      (v := fun i : Fin 3 ↦ |contribIndex A α i|)
      (fun _ _ ↦ zero_lt_one)
      (fun i _ ↦ signedOpinionCap_nonneg _ (hs_mem i))
      (by norm_num) hb₀_feas
  have hb_bud : b 0 + b 1 + b 2 ≤ 3 / 2 := by
    have h := hb_feas.budget_le
    rw [Fin.sum_univ_three] at h
    linarith
  have hb0_nn : 0 ≤ b 0 := hb_feas.nonneg (Finset.mem_univ 0)
  have hb1_nn : 0 ≤ b 1 := hb_feas.nonneg (Finset.mem_univ 1)
  have hb2_le : b 2 ≤ 1 := by
    have h := hb_feas.le_cap (Finset.mem_univ (2 : Fin 3))
    simpa [hcap] using h
  have hg0_abs : |contribIndex A α 0| = 1 / 3 := by rw [hg_eq]; norm_num
  have hg1_abs : |contribIndex A α 1| = 1 / 6 := by rw [hg_eq]; norm_num
  have hg2_abs : |contribIndex A α 2| = 1 / 2 := by rw [hg_eq]; norm_num
  have hb_obj : 2 / 3 ≤ 1 / 3 * b 0 + 1 / 6 * b 1 + 1 / 2 * b 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hg0_abs, hg1_abs, hg2_abs] at hb_opt
    have hb₀_lhs : 1 / 3 * b₀ 0 + 1 / 6 * b₀ 1 + 1 / 2 * b₀ 2 = 2 / 3 := by norm_num [b₀]
    linarith
  have hb_vals : b 0 = 1 / 2 ∧ b 1 = 0 ∧ b 2 = 1 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hmod_eq : greedyOpinionMod A α s (3 / 2) = ![1 / 2, 0, -1] := by
    ext i
    rw [greedyOpinionMod_apply]
    fin_cases i
    · change Real.sign (contribIndex A α 0) * b 0 = 1 / 2
      have hs0 : Real.sign (contribIndex A α 0) = 1 := by
        rw [hg_eq]
        exact Real.sign_of_pos (by norm_num)
      rw [hs0, hb_vals.1]
      norm_num
    · change Real.sign (contribIndex A α 1) * b 1 = 0
      rw [hb_vals.2.1, mul_zero]
    · change Real.sign (contribIndex A α 2) * b 2 = -1
      have hs2 : Real.sign (contribIndex A α 2) = -1 := by
        rw [hg_eq]
        exact Real.sign_of_neg (by norm_num)
      rw [hs2, hb_vals.2.2]
      norm_num
  have hov_s : overallOpinion A α s = 0 := by
    rw [overallOpinion_eq_dotProduct_contribIndex]
    simp [s]
  have hov_opt : overallOpinion A α (s + greedyOpinionMod A α s (3 / 2)) = 2 / 3 := by
    rw [overallOpinion_eq_dotProduct_contribIndex, hmod_eq, hg_eq]
    simp [s, dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨hloop, hα, hg_eq, hg2_neg, hmod_eq, by linarith, fun Δs hΔs hΔs_nn ↦ ?_⟩
  obtain ⟨hΔs_box, hΔs_bud⟩ := isInternalOpinionFeasible_iff.mp hΔs
  have hΔ0_le : Δs 0 ≤ 1 := by
    have h := (hΔs_box 0).2
    simpa [s] using h
  have hΔ2_nn : 0 ≤ Δs 2 := hΔs_nn 2
  have hΔ_sum : Δs 0 + Δs 1 + Δs 2 ≤ 3 / 2 := by
    rw [Fin.sum_univ_three, abs_of_nonneg (hΔs_nn 0), abs_of_nonneg (hΔs_nn 1),
      abs_of_nonneg (hΔs_nn 2)] at hΔs_bud
    exact hΔs_bud
  have hov_Δs : overallOpinion A α (s + Δs) = 1 / 3 * Δs 0 + 1 / 6 * Δs 1 - 1 / 2 * Δs 2 := by
    rw [overallOpinion_eq_dotProduct_contribIndex, hg_eq]
    simp [s, dotProduct, Fin.sum_univ_three]
    ring
  linarith

end SignedNetworkWitness

end Papers.arxiv_2103_05835
