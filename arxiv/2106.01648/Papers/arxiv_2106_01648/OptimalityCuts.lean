module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mina Roohnavazfar, Seyed Hamid Reza
   Pasandideh, "Decomposition Algorithm for the Multi-Trip Single Vehicle Routing Problem with
   AND-type Precedence Constraints", arXiv:2106.01648, https://arxiv.org/abs/2106.01648.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2106_01648.CircleBenchmark

/-!
# Logic-Based Benders Optimality Cuts, Extremal Arc Bounds, and Suboptimal Exclusion

This module formalizes the Logic-Based Benders Decomposition (LBBD) optimality cuts, extremal
incident arc-cost bounds, self-tightness at the generating allocation, and suboptimal-solution
exclusion (Theorem 1) for the Multi-Trip Single Vehicle Routing Problem with AND-Type Precedence
Constraints (MTVRP-AND), under standard Lean axioms. Global validity, `circleInstance`
counterexamples, and the dominance hierarchy are proved in `OptimalityCutValidity`.

## Main declarations

- `Papers.arxiv_2106_01648.max1ArcCost`, `Papers.arxiv_2106_01648.max2ArcCost`,
  `Papers.arxiv_2106_01648.min1ArcCost`, `Papers.arxiv_2106_01648.min2ArcCost`:
  choice-free first- and second-extremal incident arc costs over a finite node set, with
  attainment (`exists_distinct_eq_max1_max2`, `exists_distinct_eq_min1_min2`) and comparison
  inequalities (`max1ArcCost_add_max2ArcCost_le_two_mul_max1ArcCost`,
  `two_mul_min1ArcCost_le_min1ArcCost_add_min2ArcCost`).
- `Papers.arxiv_2106_01648.twoMaxBound` and `Papers.arxiv_2106_01648.minDetour`:
  cardinality-guarded two-largest removal bound and metric triangle-excess insertion lower bound
  (`minDetour_nonneg`, `minDetour_circleInstance_pos`).
- `Papers.arxiv_2106_01648.literalSimpleCut`, `Papers.arxiv_2106_01648.scaledSimpleCut`,
  `Papers.arxiv_2106_01648.fachiniArmentanoCut`, `Papers.arxiv_2106_01648.literalProposedCut`,
  `Papers.arxiv_2106_01648.twoMaxOptimalityCut`, `Papers.arxiv_2106_01648.detourOptimalityCut`:
  per-trip optimality cut families, self-tightness at the generating allocation
  (`optimalityCuts_self_tight`), and suboptimal-relaxation exclusion
  (`theorem1_suboptimal_solution_excluded`).

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`, Section 4.3
  (``, lines 713–775):
  - Equations `\eqref{cut0}`, `\eqref{cut1}`, `\eqref{cut2}`, `\eqref{relation-cut-max}`, and
    `\eqref{relation-cut-min}`.
  - Theorem 1 (``, ``, lines 755–774).

## Formalization Notes

- Equation `\eqref{cut0}` (`literalSimpleCut`) and `\eqref{cut2}` (`literalProposedCut`) admit
  cut-validity counterexamples on `circleInstance`, while scaling (`scaledSimpleCut`) and the
  guarded detour cut (`detourOptimalityCut`) are valid across all metric instances; see
  `OptimalityCutValidity`.
-/

public section

namespace Papers.arxiv_2106_01648

/-! ### 1. Extremal Incident Arc-Cost Bounds, `twoMaxBound`, and `minDetour` -/

/-- Largest outgoing arc cost `max_{j ∈ S} c i j` from node `i` to `S` (`0` when `S = ∅`). -/
noncomputable def max1ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if h : S.Nonempty then S.sup' h (c i) else 0

theorem max1ArcCost_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    max1ArcCost c S i = if h : S.Nonempty then S.sup' h (c i) else 0 := by rfl

@[simp]
theorem max1ArcCost_empty {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    max1ArcCost c ∅ i = 0 := by simp [max1ArcCost]

theorem max1ArcCost_of_nonempty {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} (h : S.Nonempty) (i : Fin (n + 1)) :
    max1ArcCost c S i = S.sup' h (c i) := by simp [max1ArcCost, h]

/-- Every element `j ∈ S` has outgoing arc cost `c i j ≤ max1ArcCost c S i`. -/
theorem le_max1ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} {i j : Fin (n + 1)} (hj : j ∈ S) :
    c i j ≤ max1ArcCost c S i := by
  have hNe : S.Nonempty := ⟨j, hj⟩
  rw [max1ArcCost_of_nonempty c hNe i]
  exact Finset.le_sup' (c i) hj

/-- Nonnegative arc costs imply `0 ≤ max1ArcCost c S i`. -/
theorem max1ArcCost_nonneg {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc : ∀ a b, 0 ≤ c a b) (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    0 ≤ max1ArcCost c S i := by
  by_cases h : S.Nonempty
  · rcases h with ⟨j, hj⟩
    exact (hc i j).trans (le_max1ArcCost c hj)
  · simp [max1ArcCost, h]

/-- Choice-free second-largest outgoing arc cost from `i` to `S` (`0` when `S.card < 2`), defined
by subtracting `max1ArcCost c S i` from the maximum pair sum over distinct `p.1 ≠ p.2` in `S`. -/
noncomputable def max2ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if h : S.offDiag.Nonempty then
    S.offDiag.sup' h (fun p ↦ c i p.1 + c i p.2) - max1ArcCost c S i
  else 0

theorem max2ArcCost_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    max2ArcCost c S i =
      if h : S.offDiag.Nonempty then
        S.offDiag.sup' h (fun p ↦ c i p.1 + c i p.2) - max1ArcCost c S i
      else 0 := by rfl

theorem max1ArcCost_add_max2ArcCost_of_two_le_card {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) {S : Finset (Fin (n + 1))} (h : 2 ≤ S.card)
    (i : Fin (n + 1)) :
    ∃ hOff : S.offDiag.Nonempty,
      max1ArcCost c S i + max2ArcCost c S i =
        S.offDiag.sup' hOff (fun p ↦ c i p.1 + c i p.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hOff : S.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  exact ⟨hOff, by simp [max2ArcCost, hOff]⟩

/-- For any two distinct elements `a, b ∈ S`, their outgoing arc-cost sum from `i` is bounded
above by `max1ArcCost c S i + max2ArcCost c S i`. -/
theorem add_le_max1ArcCost_add_max2ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} {i a b : Fin (n + 1)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    c i a + c i b ≤ max1ArcCost c S i + max2ArcCost c S i := by
  have hMem : (a, b) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  have hOff : S.offDiag.Nonempty := ⟨(a, b), hMem⟩
  have hEq : max1ArcCost c S i + max2ArcCost c S i =
      S.offDiag.sup' hOff (fun p ↦ c i p.1 + c i p.2) := by simp [max2ArcCost, hOff]
  rw [hEq]
  exact Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) ↦ c i p.1 + c i p.2) hMem

/-- Subset monotonicity of `max1ArcCost + max2ArcCost` when `2 ≤ S₁.card` and `S₁ ⊆ S₂`. -/
theorem max1ArcCost_add_max2ArcCost_mono {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S₁ S₂ : Finset (Fin (n + 1))} (hCard : 2 ≤ S₁.card) (hSub : S₁ ⊆ S₂) (i : Fin (n + 1)) :
    max1ArcCost c S₁ i + max2ArcCost c S₁ i ≤ max1ArcCost c S₂ i + max2ArcCost c S₂ i := by
  obtain ⟨hOff, hEq⟩ := max1ArcCost_add_max2ArcCost_of_two_le_card c hCard i
  rw [hEq]
  refine Finset.sup'_le hOff _ fun p hp ↦ ?_
  rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
  exact add_le_max1ArcCost_add_max2ArcCost c (hSub hp1) (hSub hp2) hne

/-- Attainment of `max1ArcCost` and `max2ArcCost` at distinct nodes `j₁ ≠ j₂` in `S` whenever
`2 ≤ S.card`. -/
theorem exists_distinct_eq_max1_max2 {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} (hCard : 2 ≤ S.card) (i : Fin (n + 1)) :
    ∃ j₁ ∈ S, ∃ j₂ ∈ S, j₁ ≠ j₂ ∧
      c i j₁ = max1ArcCost c S i ∧ c i j₂ = max2ArcCost c S i ∧
      (∀ j ∈ S, c i j ≤ max1ArcCost c S i) ∧
      (∀ j ∈ S.erase j₁, c i j ≤ max2ArcCost c S i) := by
  have hSNe : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₁, hj₁S, hj₁Eq⟩ := Finset.exists_mem_eq_sup' hSNe (c i)
  have hMax1 : max1ArcCost c S i = c i j₁ := by rw [max1ArcCost_of_nonempty c hSNe i, hj₁Eq]
  have hEraseCard : 1 ≤ (S.erase j₁).card := by
    rw [Finset.card_erase_of_mem hj₁S]; omega
  have hEraseNe : (S.erase j₁).Nonempty := Finset.card_pos.mp hEraseCard
  obtain ⟨j₂, hj₂Er, hj₂Eq⟩ := Finset.exists_mem_eq_sup' hEraseNe (c i)
  rcases Finset.mem_erase.mp hj₂Er with ⟨hj₂Ne, hj₂S⟩
  have hMem12 : (j₁, j₂) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hj₁S, hj₂S, hj₂Ne.symm⟩
  have hOff : S.offDiag.Nonempty := ⟨(j₁, j₂), hMem12⟩
  have hSupEq : S.offDiag.sup' hOff (fun p ↦ c i p.1 + c i p.2) = c i j₁ + c i j₂ := by
    refine le_antisymm (Finset.sup'_le hOff _ fun p hp ↦ ?_) ?_
    · rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
      have h1Le : ∀ j ∈ S, c i j ≤ c i j₁ := fun j hj ↦ hMax1 ▸ le_max1ArcCost c hj
      have h2Le : ∀ j ∈ S.erase j₁, c i j ≤ c i j₂ := fun j hj ↦
        hj₂Eq ▸ Finset.le_sup' (c i) hj
      by_cases hp1j : p.1 = j₁
      · subst hp1j
        have hp2Er : p.2 ∈ S.erase p.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩
        linarith [h2Le p.2 hp2Er]
      · have hp1Er : p.1 ∈ S.erase j₁ := Finset.mem_erase.mpr ⟨hp1j, hp1⟩
        linarith [h2Le p.1 hp1Er, h1Le p.2 hp2]
    · exact Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) ↦ c i p.1 + c i p.2) hMem12
  have hMax2 : max2ArcCost c S i = c i j₂ := by
    rw [max2ArcCost_def]; simp only [hOff, ↓reduceDIte, hSupEq, hMax1]; ring
  refine ⟨j₁, hj₁S, j₂, hj₂S, hj₂Ne.symm, hMax1.symm, hMax2.symm,
    fun j hj ↦ le_max1ArcCost c hj, fun j hj ↦ ?_⟩
  rw [hMax2, ← hj₂Eq]
  exact Finset.le_sup' (c i) hj

/-- Sum of the two largest outgoing arc costs into `S` (`2 ≤ S.card`) is at most twice the
largest outgoing arc cost. -/
theorem max1ArcCost_add_max2ArcCost_le_two_mul_max1ArcCost {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) {S : Finset (Fin (n + 1))} (hCard : 2 ≤ S.card)
    (i : Fin (n + 1)) :
    max1ArcCost c S i + max2ArcCost c S i ≤ 2 * max1ArcCost c S i := by
  obtain ⟨_, _, j₂, hj₂S, _, _, hEq2, hLe1, _⟩ := exists_distinct_eq_max1_max2 c hCard i
  linarith [hLe1 j₂ hj₂S]

/-- Strict separation witness on `circleInstance`: for node `4` and neighbor set `{0, 3}`,
`max1ArcCost + max2ArcCost = 160 < 200 = 2 * max1ArcCost`. -/
theorem max1ArcCost_add_max2ArcCost_lt_two_mul_circleInstance :
    let S : Finset (Fin 6) := {0, 3}
    max1ArcCost circleInstance.cost S 4 + max2ArcCost circleInstance.cost S 4 = 160 ∧
      2 * max1ArcCost circleInstance.cost S 4 = 200 ∧
      max1ArcCost circleInstance.cost S 4 + max2ArcCost circleInstance.cost S 4 <
        2 * max1ArcCost circleInstance.cost S 4 := by
  intro S
  have hCard : 2 ≤ S.card := by decide
  have hM1 : max1ArcCost circleInstance.cost S 4 = 100 := by
    refine le_antisymm ?_ ?_
    · rw [max1ArcCost_of_nonempty _ ⟨0, by decide⟩]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rw [circleInstance_cost, circleDist_def]
      fin_cases j <;> simp_all [S]
      norm_num
    · have h3 := le_max1ArcCost circleInstance.cost (by decide : (3 : Fin 6) ∈ S) (i := 4)
      have hVal : circleInstance.cost 4 3 = 100 := by
        rw [circleInstance_cost, circleDist_def]; simp
      linarith
  have hSum : max1ArcCost circleInstance.cost S 4 + max2ArcCost circleInstance.cost S 4 = 160 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨hOff, hEq⟩ := max1ArcCost_add_max2ArcCost_of_two_le_card circleInstance.cost hCard 4
      rw [hEq]
      refine Finset.sup'_le hOff _ fun p hp ↦ ?_
      rcases p with ⟨a, b⟩
      rcases Finset.mem_offDiag.mp hp with ⟨ha, hb, hab⟩
      rw [circleInstance_cost, circleDist_def]
      fin_cases a <;> fin_cases b <;> simp_all [S]
      all_goals norm_num
    · have h03 := add_le_max1ArcCost_add_max2ArcCost circleInstance.cost
        (by decide : (0 : Fin 6) ∈ S) (by decide : (3 : Fin 6) ∈ S) (by decide) (i := 4)
      have hVal0 : circleInstance.cost 4 0 = 60 := by
        rw [circleInstance_cost, circleDist_def]; simp
      have hVal3 : circleInstance.cost 4 3 = 100 := by
        rw [circleInstance_cost, circleDist_def]; simp
      linarith
  exact ⟨hSum, by linarith, by linarith⟩

/-- Smallest outgoing arc cost `min_{j ∈ S} c i j` from node `i` to `S` (`0` when `S = ∅`). -/
noncomputable def min1ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if h : S.Nonempty then S.inf' h (c i) else 0

theorem min1ArcCost_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    min1ArcCost c S i = if h : S.Nonempty then S.inf' h (c i) else 0 := by rfl

@[simp]
theorem min1ArcCost_empty {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    min1ArcCost c ∅ i = 0 := by simp [min1ArcCost]

theorem min1ArcCost_of_nonempty {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} (h : S.Nonempty) (i : Fin (n + 1)) :
    min1ArcCost c S i = S.inf' h (c i) := by simp [min1ArcCost, h]

/-- Every element `j ∈ S` satisfies `min1ArcCost c S i ≤ c i j`. -/
theorem min1ArcCost_le {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} {i j : Fin (n + 1)} (hj : j ∈ S) :
    min1ArcCost c S i ≤ c i j := by
  have hNe : S.Nonempty := ⟨j, hj⟩
  rw [min1ArcCost_of_nonempty c hNe i]
  exact Finset.inf'_le (c i) hj

/-- Choice-free second-smallest outgoing arc cost from `i` to `S` (`0` when `S.card < 2`), defined
by subtracting `min1ArcCost c S i` from the minimum pair sum over distinct `p.1 ≠ p.2` in `S`. -/
noncomputable def min2ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if h : S.offDiag.Nonempty then
    S.offDiag.inf' h (fun p ↦ c i p.1 + c i p.2) - min1ArcCost c S i
  else 0

theorem min2ArcCost_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    min2ArcCost c S i =
      if h : S.offDiag.Nonempty then
        S.offDiag.inf' h (fun p ↦ c i p.1 + c i p.2) - min1ArcCost c S i
      else 0 := by rfl

theorem min1ArcCost_add_min2ArcCost_of_two_le_card {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) {S : Finset (Fin (n + 1))} (h : 2 ≤ S.card)
    (i : Fin (n + 1)) :
    ∃ hOff : S.offDiag.Nonempty,
      min1ArcCost c S i + min2ArcCost c S i =
        S.offDiag.inf' hOff (fun p ↦ c i p.1 + c i p.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hOff : S.offDiag.Nonempty := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  exact ⟨hOff, by simp [min2ArcCost, hOff]⟩

/-- For any two distinct elements `a, b ∈ S`, their outgoing arc-cost sum from `i` is bounded
below by `min1ArcCost c S i + min2ArcCost c S i`. -/
theorem min1ArcCost_add_min2ArcCost_le_add {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} {i a b : Fin (n + 1)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    min1ArcCost c S i + min2ArcCost c S i ≤ c i a + c i b := by
  have hMem : (a, b) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
  have hOff : S.offDiag.Nonempty := ⟨(a, b), hMem⟩
  have hEq : min1ArcCost c S i + min2ArcCost c S i =
      S.offDiag.inf' hOff (fun p ↦ c i p.1 + c i p.2) := by simp [min2ArcCost, hOff]
  rw [hEq]
  exact Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) ↦ c i p.1 + c i p.2) hMem

/-- Attainment of `min1ArcCost` and `min2ArcCost` at distinct nodes `j₁ ≠ j₂` in `S` whenever
`2 ≤ S.card`. -/
theorem exists_distinct_eq_min1_min2 {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {S : Finset (Fin (n + 1))} (hCard : 2 ≤ S.card) (i : Fin (n + 1)) :
    ∃ j₁ ∈ S, ∃ j₂ ∈ S, j₁ ≠ j₂ ∧
      c i j₁ = min1ArcCost c S i ∧ c i j₂ = min2ArcCost c S i ∧
      (∀ j ∈ S, min1ArcCost c S i ≤ c i j) ∧
      (∀ j ∈ S.erase j₁, min2ArcCost c S i ≤ c i j) := by
  have hSNe : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₁, hj₁S, hj₁Eq⟩ := Finset.exists_mem_eq_inf' hSNe (c i)
  have hMin1 : min1ArcCost c S i = c i j₁ := by rw [min1ArcCost_of_nonempty c hSNe i, hj₁Eq]
  have hEraseCard : 1 ≤ (S.erase j₁).card := by
    rw [Finset.card_erase_of_mem hj₁S]; omega
  have hEraseNe : (S.erase j₁).Nonempty := Finset.card_pos.mp hEraseCard
  obtain ⟨j₂, hj₂Er, hj₂Eq⟩ := Finset.exists_mem_eq_inf' hEraseNe (c i)
  rcases Finset.mem_erase.mp hj₂Er with ⟨hj₂Ne, hj₂S⟩
  have hMem12 : (j₁, j₂) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hj₁S, hj₂S, hj₂Ne.symm⟩
  have hOff : S.offDiag.Nonempty := ⟨(j₁, j₂), hMem12⟩
  have hInfEq : S.offDiag.inf' hOff (fun p ↦ c i p.1 + c i p.2) = c i j₁ + c i j₂ := by
    refine le_antisymm ?_ (Finset.le_inf' hOff _ fun p hp ↦ ?_)
    · exact Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) ↦ c i p.1 + c i p.2) hMem12
    · rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hpne⟩
      have h1Le : ∀ j ∈ S, c i j₁ ≤ c i j := fun j hj ↦ hMin1 ▸ min1ArcCost_le c hj
      have h2Le : ∀ j ∈ S.erase j₁, c i j₂ ≤ c i j := fun j hj ↦
        hj₂Eq ▸ Finset.inf'_le (c i) hj
      by_cases hp1j : p.1 = j₁
      · subst hp1j
        have hp2Er : p.2 ∈ S.erase p.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩
        linarith [h2Le p.2 hp2Er]
      · have hp1Er : p.1 ∈ S.erase j₁ := Finset.mem_erase.mpr ⟨hp1j, hp1⟩
        linarith [h2Le p.1 hp1Er, h1Le p.2 hp2]
  have hMin2 : min2ArcCost c S i = c i j₂ := by
    rw [min2ArcCost_def]; simp only [hOff, ↓reduceDIte, hInfEq, hMin1]; ring
  refine ⟨j₁, hj₁S, j₂, hj₂S, hj₂Ne.symm, hMin1.symm, hMin2.symm,
    fun j hj ↦ min1ArcCost_le c hj, fun j hj ↦ ?_⟩
  rw [hMin2, ← hj₂Eq]
  exact Finset.inf'_le (c i) hj

/-- Twice the smallest outgoing arc cost into `S` (`2 ≤ S.card`) is at most the sum of the two
smallest outgoing arc costs. -/
theorem two_mul_min1ArcCost_le_min1ArcCost_add_min2ArcCost {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → ℝ) {S : Finset (Fin (n + 1))} (hCard : 2 ≤ S.card)
    (i : Fin (n + 1)) :
    2 * min1ArcCost c S i ≤ min1ArcCost c S i + min2ArcCost c S i := by
  obtain ⟨_, _, j₂, hj₂S, _, _, hEq2, hLe1, _⟩ := exists_distinct_eq_min1_min2 c hCard i
  linarith [hLe1 j₂ hj₂S]

/-- Strict separation witness on `circleInstance`: for node `1` and neighbor set `{0, 3, 5}`,
`2 * min1ArcCost = 56 < 88 = min1ArcCost + min2ArcCost`. -/
theorem two_mul_min1ArcCost_lt_min1ArcCost_add_min2ArcCost_circleInstance :
    let S : Finset (Fin 6) := {0, 3, 5}
    2 * min1ArcCost circleInstance.cost S 1 = 56 ∧
      min1ArcCost circleInstance.cost S 1 + min2ArcCost circleInstance.cost S 1 = 88 ∧
      2 * min1ArcCost circleInstance.cost S 1 <
        min1ArcCost circleInstance.cost S 1 + min2ArcCost circleInstance.cost S 1 := by
  intro S
  have hCard : 2 ≤ S.card := by decide
  have hMin1 : min1ArcCost circleInstance.cost S 1 = 28 := by
    refine le_antisymm ?_ ?_
    · have h5 := min1ArcCost_le circleInstance.cost (by decide : (5 : Fin 6) ∈ S) (i := 1)
      have hVal : circleInstance.cost 1 5 = 28 := by
        rw [circleInstance_cost, circleDist_def]; simp
      linarith
    · rw [min1ArcCost_of_nonempty _ ⟨0, by decide⟩]
      refine Finset.le_inf' _ _ fun j hj ↦ ?_
      rw [circleInstance_cost, circleDist_def]
      fin_cases j <;> simp_all [S]
      all_goals norm_num
  have hSum : min1ArcCost circleInstance.cost S 1 + min2ArcCost circleInstance.cost S 1 = 88 := by
    refine le_antisymm ?_ ?_
    · have h35 := min1ArcCost_add_min2ArcCost_le_add circleInstance.cost
        (by decide : (3 : Fin 6) ∈ S) (by decide : (5 : Fin 6) ∈ S) (by decide) (i := 1)
      have hVal3 : circleInstance.cost 1 3 = 60 := by
        rw [circleInstance_cost, circleDist_def]; simp
      have hVal5 : circleInstance.cost 1 5 = 28 := by
        rw [circleInstance_cost, circleDist_def]; simp
      linarith
    · obtain ⟨hOff, hEq⟩ := min1ArcCost_add_min2ArcCost_of_two_le_card circleInstance.cost hCard 1
      rw [hEq]
      refine Finset.le_inf' hOff _ fun p hp ↦ ?_
      rcases p with ⟨a, b⟩
      rcases Finset.mem_offDiag.mp hp with ⟨ha, hb, hab⟩
      rw [circleInstance_cost, circleDist_def]
      fin_cases a <;> fin_cases b <;> simp_all [S]
      all_goals norm_num
  exact ⟨by linarith, hSum, by linarith⟩

/-- Cardinality-guarded removal coefficient on cluster `H` at node `i`: equals the sum of the two
largest incident arc costs `max1ArcCost + max2ArcCost` over `H.erase i` when `3 ≤ H.card`, and
`2 * max1ArcCost` when `H.card ≤ 2` (accounting for the back-and-forth tour on a 2-node cluster). -/
noncomputable def twoMaxBound {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (H : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  if 3 ≤ H.card then max1ArcCost c (H.erase i) i + max2ArcCost c (H.erase i) i
  else 2 * max1ArcCost c (H.erase i) i

theorem twoMaxBound_def {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    (H : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    twoMaxBound c H i =
      if 3 ≤ H.card then max1ArcCost c (H.erase i) i + max2ArcCost c (H.erase i) i
      else 2 * max1ArcCost c (H.erase i) i := by rfl

theorem twoMaxBound_eq_max1_add_max2 {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {H : Finset (Fin (n + 1))} (hCard : 3 ≤ H.card) (i : Fin (n + 1)) :
    twoMaxBound c H i = max1ArcCost c (H.erase i) i + max2ArcCost c (H.erase i) i := by
  simp [twoMaxBound, hCard]

theorem twoMaxBound_eq_two_mul_max1 {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {H : Finset (Fin (n + 1))} (hCard : H.card < 3) (i : Fin (n + 1)) :
    twoMaxBound c H i = 2 * max1ArcCost c (H.erase i) i := by
  simp [twoMaxBound, not_le.mpr hCard]

/-- For every `i ∈ H`, `twoMaxBound c H i ≤ 2 * max1ArcCost c (H.erase i) i`. -/
theorem twoMaxBound_le_two_mul_max1ArcCost {n : ℕ} (c : Fin (n + 1) → Fin (n + 1) → ℝ)
    {H : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∈ H) :
    twoMaxBound c H i ≤ 2 * max1ArcCost c (H.erase i) i := by
  by_cases h3 : 3 ≤ H.card
  · rw [twoMaxBound_eq_max1_add_max2 c h3 i]
    have hErCard : 2 ≤ (H.erase i).card := by
      rw [Finset.card_erase_of_mem hi]; omega
    exact max1ArcCost_add_max2ArcCost_le_two_mul_max1ArcCost c hErCard i
  · rw [twoMaxBound_eq_two_mul_max1 c (not_le.mp h3) i]

/-- Under nonnegative arc costs, `0 ≤ twoMaxBound c H i`. -/
theorem twoMaxBound_nonneg {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hc : ∀ a b, 0 ≤ c a b) (H : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    0 ≤ twoMaxBound c H i := by
  by_cases h3 : 3 ≤ H.card
  · rw [twoMaxBound_eq_max1_add_max2 c h3 i]
    have hErCard : 2 ≤ (H.erase i).card := by
      by_cases hi : i ∈ H
      · rw [Finset.card_erase_of_mem hi]; omega
      · rw [Finset.erase_eq_of_notMem hi]; omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (H.erase i).card)
    exact (add_nonneg (hc i a) (hc i b)).trans (add_le_max1ArcCost_add_max2ArcCost c ha hb hab)
  · rw [twoMaxBound_eq_two_mul_max1 c (not_le.mp h3) i]
    linarith [max1ArcCost_nonneg hc (H.erase i) i]

/-- Instance-wide minimum triangle-inequality insertion detour
`min_{g ≠ i, o ≠ i} (c g i + c i o - c g o)` for node `i` (`0` when `n = 0`). -/
noncomputable def minDetour {n : ℕ} (I : RoutingInstance n) (i : Fin (n + 1)) : ℝ :=
  let S := (Finset.univ : Finset (Fin (n + 1))).erase i
  if h : S.Nonempty then
    (S ×ˢ S).inf' (h.product h) (fun p ↦ I.cost p.1 i + I.cost i p.2 - I.cost p.1 p.2)
  else 0

theorem minDetour_def {n : ℕ} (I : RoutingInstance n) (i : Fin (n + 1)) :
    minDetour I i =
      let S := (Finset.univ : Finset (Fin (n + 1))).erase i
      if h : S.Nonempty then
        (S ×ˢ S).inf' (h.product h) (fun p ↦ I.cost p.1 i + I.cost i p.2 - I.cost p.1 p.2)
      else 0 := by rfl

/-- For any nodes `g ≠ i` and `o ≠ i`, `minDetour I i` bounds the insertion detour
`I.cost g i + I.cost i o - I.cost g o` from below. -/
theorem minDetour_le {n : ℕ} (I : RoutingInstance n) {i g o : Fin (n + 1)}
    (hg : g ≠ i) (ho : o ≠ i) :
    minDetour I i ≤ I.cost g i + I.cost i o - I.cost g o := by
  let S := (Finset.univ : Finset (Fin (n + 1))).erase i
  have hgS : g ∈ S := Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩
  have hoS : o ∈ S := Finset.mem_erase.mpr ⟨ho, Finset.mem_univ o⟩
  have hMem : (g, o) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hgS, hoS⟩
  have hNe : S.Nonempty := ⟨g, hgS⟩
  rw [minDetour_def]
  simp only [S, hNe, ↓reduceDIte]
  exact Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) ↦
    I.cost p.1 i + I.cost i p.2 - I.cost p.1 p.2) hMem

/-- On any metric routing instance, `minDetour I i` is nonnegative for every node `i`. -/
theorem minDetour_nonneg {n : ℕ} {I : RoutingInstance n} (hMet : IsMetricInstance I)
    (i : Fin (n + 1)) : 0 ≤ minDetour I i := by
  rw [minDetour_def]
  dsimp only
  split_ifs with hNe
  · refine Finset.le_inf' _ _ fun p _ ↦ ?_
    linarith [hMet.2.2 p.1 i p.2]
  · exact le_rfl

/-- Exact customer detour lower bounds `(8, 8, 24, 24, 8)` on `circleInstance`, showing strict
positivity `0 < minDetour circleInstance i` for every customer `i ∈ customerFinset 5`. -/
theorem minDetour_circleInstance_pos :
    minDetour circleInstance 1 = 8 ∧
      minDetour circleInstance 2 = 8 ∧
      minDetour circleInstance 3 = 24 ∧
      minDetour circleInstance 4 = 24 ∧
      minDetour circleInstance 5 = 8 ∧
      ∀ i ∈ customerFinset 5, 0 < minDetour circleInstance i := by
  have hBound : ∀ (i g₀ o₀ : Fin 6) (v : ℝ),
      g₀ ≠ i → o₀ ≠ i →
      circleDist g₀ i + circleDist i o₀ - circleDist g₀ o₀ = v →
      (∀ g o : Fin 6, g ≠ i → o ≠ i →
        v ≤ circleDist g i + circleDist i o - circleDist g o) →
      minDetour circleInstance i = v := by
    intro i g₀ o₀ v hg₀ ho₀ hEq hAll
    refine le_antisymm ?_ ?_
    · have hLe := minDetour_le circleInstance hg₀ ho₀
      simpa [circleInstance_cost, hEq] using hLe
    · rw [minDetour_def]
      have hNe : ((Finset.univ : Finset (Fin 6)).erase i).Nonempty :=
        ⟨g₀, Finset.mem_erase.mpr ⟨hg₀, Finset.mem_univ g₀⟩⟩
      simp only [hNe, ↓reduceDIte, circleInstance_cost]
      refine Finset.le_inf' _ _ fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact hAll p.1 p.2 (Finset.mem_erase.mp hp1).1 (Finset.mem_erase.mp hp2).1
  have h1 : minDetour circleInstance 1 = 8 :=
    hBound 1 3 5 8 (by decide) (by decide) (by rw [circleDist_def]; norm_num) fun g o hg ho ↦ by
      rw [circleDist_def]
      fin_cases g <;> fin_cases o <;>
        (try exact (hg rfl).elim) <;> (try exact (ho rfl).elim) <;>
        (simp; norm_num)
  have h2 : minDetour circleInstance 2 = 8 :=
    hBound 2 0 3 8 (by decide) (by decide) (by rw [circleDist_def]; norm_num) fun g o hg ho ↦ by
      rw [circleDist_def]
      fin_cases g <;> fin_cases o <;>
        (try exact (hg rfl).elim) <;> (try exact (ho rfl).elim) <;>
        (simp; norm_num)
  have h3 : minDetour circleInstance 3 = 24 :=
    hBound 3 1 2 24 (by decide) (by decide) (by rw [circleDist_def]; norm_num) fun g o hg ho ↦ by
      rw [circleDist_def]
      fin_cases g <;> fin_cases o <;>
        (try exact (hg rfl).elim) <;> (try exact (ho rfl).elim) <;>
        (simp; norm_num)
  have h4 : minDetour circleInstance 4 = 24 :=
    hBound 4 0 5 24 (by decide) (by decide) (by rw [circleDist_def]; norm_num) fun g o hg ho ↦ by
      rw [circleDist_def]
      fin_cases g <;> fin_cases o <;>
        (try exact (hg rfl).elim) <;> (try exact (ho rfl).elim) <;>
        (simp; norm_num)
  have h5 : minDetour circleInstance 5 = 8 :=
    hBound 5 1 4 8 (by decide) (by decide) (by rw [circleDist_def]; norm_num) fun g o hg ho ↦ by
      rw [circleDist_def]
      fin_cases g <;> fin_cases o <;>
        (try exact (hg rfl).elim) <;> (try exact (ho rfl).elim) <;>
        (simp; norm_num)
  refine ⟨h1, h2, h3, h4, h5, fun i hi ↦ ?_⟩
  rw [mem_customerFinset_iff] at hi
  fin_cases i
  · exact (hi rfl).elim
  · change 0 < minDetour circleInstance 1; linarith [h1]
  · change 0 < minDetour circleInstance 2; linarith [h2]
  · change 0 < minDetour circleInstance 3; linarith [h3]
  · change 0 < minDetour circleInstance 4; linarith [h4]
  · change 0 < minDetour circleInstance 5; linarith [h5]

/-! ### 2. Optimality Cut Families and Suboptimal-Solution Exclusion -/

/-- Unscaled simple optimality-cut lower-bound functional
`Z(Hbar) - ∑_{i ∈ Hbar} (1 - x_{ir})`. -/
noncomputable def literalSimpleCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) : ℝ :=
  clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r)

theorem literalSimpleCutFn_def {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    literalSimpleCutFn I Hbar r p =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) := by rfl

@[simp, grind =]
theorem literalSimpleCutFn_apply {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    literalSimpleCutFn I Hbar r p =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) := by rfl

/-- Literal unscaled simple per-trip optimality cut
`Z(Hbar) - ∑_{i ∈ Hbar} (1 - x_{ir}) ≤ σ_r`. -/
noncomputable def literalSimpleCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) : Prop :=
  literalSimpleCutFn I (masterCluster xBar r) r (x, u) ≤ σ r

theorem literalSimpleCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) :
    literalSimpleCut I xBar r x u σ =
      (literalSimpleCutFn I (masterCluster xBar r) r (x, u) ≤ σ r) := by rfl

@[simp, grind =]
theorem literalSimpleCut_iff {n : ℕ} {I : RoutingInstance n}
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} :
    literalSimpleCut I xBar r x u σ ↔
      clusterOptimalCost I (masterCluster xBar r) -
        ∑ i ∈ masterCluster xBar r, (1 - x i r) ≤ σ r := by rfl

/-- Big-`M` scaled simple optimality-cut lower-bound functional
`Z(Hbar) - Z(Hbar) * ∑_{i ∈ Hbar} (1 - x_{ir})`. -/
noncomputable def scaledSimpleCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) : ℝ :=
  clusterOptimalCost I Hbar - clusterOptimalCost I Hbar * ∑ i ∈ Hbar, (1 - p.1 i r)

theorem scaledSimpleCutFn_def {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    scaledSimpleCutFn I Hbar r p =
      clusterOptimalCost I Hbar - clusterOptimalCost I Hbar * ∑ i ∈ Hbar, (1 - p.1 i r) := by rfl

@[simp, grind =]
theorem scaledSimpleCutFn_apply {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    scaledSimpleCutFn I Hbar r p =
      clusterOptimalCost I Hbar - clusterOptimalCost I Hbar * ∑ i ∈ Hbar, (1 - p.1 i r) := by rfl

/-- Scaled simple integer Benders optimality cut
`Z(Hbar) - Z(Hbar) * ∑_{i ∈ Hbar} (1 - x_{ir}) ≤ σ_r`. -/
noncomputable def scaledSimpleCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) : Prop :=
  scaledSimpleCutFn I (masterCluster xBar r) r (x, u) ≤ σ r

theorem scaledSimpleCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) :
    scaledSimpleCut I xBar r x u σ =
      (scaledSimpleCutFn I (masterCluster xBar r) r (x, u) ≤ σ r) := by rfl

@[simp, grind =]
theorem scaledSimpleCut_iff {n : ℕ} {I : RoutingInstance n}
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} :
    scaledSimpleCut I xBar r x u σ ↔
      clusterOptimalCost I (masterCluster xBar r) -
        clusterOptimalCost I (masterCluster xBar r) *
          ∑ i ∈ masterCluster xBar r, (1 - x i r) ≤ σ r := by rfl

/-- Fachini–Armentano optimality-cut lower-bound functional
`Z(Hbar) - ∑_{i ∈ Hbar} (1 - x_{ir}) * (2 * max_{j ∈ Hbar \ {i}} c_{ij})`. -/
noncomputable def fachiniArmentanoCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) : ℝ :=
  clusterOptimalCost I Hbar -
    ∑ i ∈ Hbar, (1 - p.1 i r) * (2 * max1ArcCost I.cost (Hbar.erase i) i)

theorem fachiniArmentanoCutFn_def {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    fachiniArmentanoCutFn I Hbar r p =
      clusterOptimalCost I Hbar -
        ∑ i ∈ Hbar, (1 - p.1 i r) * (2 * max1ArcCost I.cost (Hbar.erase i) i) := by rfl

@[simp, grind =]
theorem fachiniArmentanoCutFn_apply {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    fachiniArmentanoCutFn I Hbar r p =
      clusterOptimalCost I Hbar -
        ∑ i ∈ Hbar, (1 - p.1 i r) * (2 * max1ArcCost I.cost (Hbar.erase i) i) := by rfl

/-- Fachini–Armentano per-trip optimality cut `fachiniArmentanoCutFn I Hbar r (x, u) ≤ σ_r`. -/
noncomputable def fachiniArmentanoCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) : Prop :=
  fachiniArmentanoCutFn I (masterCluster xBar r) r (x, u) ≤ σ r

theorem fachiniArmentanoCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) :
    fachiniArmentanoCut I xBar r x u σ =
      (fachiniArmentanoCutFn I (masterCluster xBar r) r (x, u) ≤ σ r) := by rfl

@[simp, grind =]
theorem fachiniArmentanoCut_iff {n : ℕ} {I : RoutingInstance n}
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} :
    fachiniArmentanoCut I xBar r x u σ ↔
      fachiniArmentanoCutFn I (masterCluster xBar r) r (x, u) ≤ σ r := by rfl

/-- Literal proposed optimality-cut functional combining unguarded `(max₁ + max₂)` node-removal
discounts on `Hbar` with `(min₁ + min₂)` node-addition increments on `Finset.univ \ Hbar`. -/
noncomputable def literalProposedCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) : ℝ :=
  clusterOptimalCost I Hbar -
    ∑ i ∈ Hbar, (1 - p.1 i r) *
      (max1ArcCost I.cost (Hbar.erase i) i + max2ArcCost I.cost (Hbar.erase i) i) +
    ∑ i ∈ Finset.univ \ Hbar, p.1 i r *
      (min1ArcCost I.cost ((masterCluster p.1 r).erase i) i +
        min2ArcCost I.cost ((masterCluster p.1 r).erase i) i)

theorem literalProposedCutFn_def {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    literalProposedCutFn I Hbar r p =
      clusterOptimalCost I Hbar -
        ∑ i ∈ Hbar, (1 - p.1 i r) *
          (max1ArcCost I.cost (Hbar.erase i) i + max2ArcCost I.cost (Hbar.erase i) i) +
        ∑ i ∈ Finset.univ \ Hbar, p.1 i r *
          (min1ArcCost I.cost ((masterCluster p.1 r).erase i) i +
            min2ArcCost I.cost ((masterCluster p.1 r).erase i) i) := by rfl

@[simp, grind =]
theorem literalProposedCutFn_apply {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    literalProposedCutFn I Hbar r p =
      clusterOptimalCost I Hbar -
        ∑ i ∈ Hbar, (1 - p.1 i r) *
          (max1ArcCost I.cost (Hbar.erase i) i + max2ArcCost I.cost (Hbar.erase i) i) +
        ∑ i ∈ Finset.univ \ Hbar, p.1 i r *
          (min1ArcCost I.cost ((masterCluster p.1 r).erase i) i +
            min2ArcCost I.cost ((masterCluster p.1 r).erase i) i) := by rfl

/-- Literal proposed per-trip optimality cut `literalProposedCutFn I Hbar r (x, u) ≤ σ_r`. -/
noncomputable def literalProposedCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) : Prop :=
  literalProposedCutFn I (masterCluster xBar r) r (x, u) ≤ σ r

theorem literalProposedCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) :
    literalProposedCut I xBar r x u σ =
      (literalProposedCutFn I (masterCluster xBar r) r (x, u) ≤ σ r) := by rfl

@[simp, grind =]
theorem literalProposedCut_iff {n : ℕ} {I : RoutingInstance n}
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} :
    literalProposedCut I xBar r x u σ ↔
      literalProposedCutFn I (masterCluster xBar r) r (x, u) ≤ σ r := by rfl

/-- Two-maximum Benders optimality-cut functional
`Z(Hbar) - ∑_{i ∈ Hbar} (1 - x_{ir}) * twoMaxBound I.cost Hbar i`. -/
noncomputable def twoMaxOptimalityCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) : ℝ :=
  clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) * twoMaxBound I.cost Hbar i

theorem twoMaxOptimalityCutFn_def {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    twoMaxOptimalityCutFn I Hbar r p =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) * twoMaxBound I.cost Hbar i := by rfl

@[simp, grind =]
theorem twoMaxOptimalityCutFn_apply {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    twoMaxOptimalityCutFn I Hbar r p =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) * twoMaxBound I.cost Hbar i := by rfl

/-- Two-maximum per-trip optimality cut `twoMaxOptimalityCutFn I Hbar r (x, u) ≤ σ_r`. -/
noncomputable def twoMaxOptimalityCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) : Prop :=
  twoMaxOptimalityCutFn I (masterCluster xBar r) r (x, u) ≤ σ r

theorem twoMaxOptimalityCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) :
    twoMaxOptimalityCut I xBar r x u σ =
      (twoMaxOptimalityCutFn I (masterCluster xBar r) r (x, u) ≤ σ r) := by rfl

@[simp, grind =]
theorem twoMaxOptimalityCut_iff {n : ℕ} {I : RoutingInstance n}
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} :
    twoMaxOptimalityCut I xBar r x u σ ↔
      twoMaxOptimalityCutFn I (masterCluster xBar r) r (x, u) ≤ σ r := by rfl

/-- Sharp repaired detour Benders optimality-cut functional combining `twoMaxBound` removal
discounts on `Hbar` with `minDetour` triangle-excess increments on `Finset.univ \ Hbar`. -/
noncomputable def detourOptimalityCutFn {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) : ℝ :=
  clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) * twoMaxBound I.cost Hbar i +
    ∑ i ∈ Finset.univ \ Hbar, p.1 i r * minDetour I i

theorem detourOptimalityCutFn_def {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    detourOptimalityCutFn I Hbar r p =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) * twoMaxBound I.cost Hbar i +
        ∑ i ∈ Finset.univ \ Hbar, p.1 i r * minDetour I i := by rfl

@[simp, grind =]
theorem detourOptimalityCutFn_apply {n : ℕ} (I : RoutingInstance n)
    (Hbar : Finset (Fin (n + 1))) (r : Fin I.maxTrips)
    (p : (Fin (n + 1) → Fin I.maxTrips → ℝ) × (Fin I.maxTrips → ℝ)) :
    detourOptimalityCutFn I Hbar r p =
      clusterOptimalCost I Hbar - ∑ i ∈ Hbar, (1 - p.1 i r) * twoMaxBound I.cost Hbar i +
        ∑ i ∈ Finset.univ \ Hbar, p.1 i r * minDetour I i := by rfl

/-- Sharp repaired detour per-trip optimality cut `detourOptimalityCutFn I Hbar r (x, u) ≤ σ_r`. -/
noncomputable def detourOptimalityCut {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) : Prop :=
  detourOptimalityCutFn I (masterCluster xBar r) r (x, u) ≤ σ r

theorem detourOptimalityCut_def {n : ℕ} (I : RoutingInstance n)
    (xBar : Fin (n + 1) → Fin I.maxTrips → ℝ) (r : Fin I.maxTrips)
    (x : Fin (n + 1) → Fin I.maxTrips → ℝ) (u : Fin I.maxTrips → ℝ)
    (σ : Fin I.maxTrips → ℝ) :
    detourOptimalityCut I xBar r x u σ =
      (detourOptimalityCutFn I (masterCluster xBar r) r (x, u) ≤ σ r) := by rfl

@[simp, grind =]
theorem detourOptimalityCut_iff {n : ℕ} {I : RoutingInstance n}
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} {u : Fin I.maxTrips → ℝ}
    {σ : Fin I.maxTrips → ℝ} :
    detourOptimalityCut I xBar r x u σ ↔
      detourOptimalityCutFn I (masterCluster xBar r) r (x, u) ≤ σ r := by rfl

/-- Self-tightness of all six optimality-cut functionals at any `(x, u)` matching a binary
generating allocation `xBar` on trip `r`: each cut functional equals
`clusterOptimalCost I (masterCluster xBar r)`, so satisfying any of the six cuts implies
`clusterOptimalCost I (masterCluster xBar r) ≤ σ r`. -/
theorem optimalityCuts_self_tight {n : ℕ} (I : RoutingInstance n)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} {r : Fin I.maxTrips}
    (hxBarBin : ∀ i, xBar i r = 0 ∨ xBar i r = 1)
    {x : Fin (n + 1) → Fin I.maxTrips → ℝ} (u : Fin I.maxTrips → ℝ)
    (hxEq : ∀ i, x i r = xBar i r) (σ : Fin I.maxTrips → ℝ) :
    let Hbar := masterCluster xBar r
    literalSimpleCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar ∧
      scaledSimpleCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar ∧
      fachiniArmentanoCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar ∧
      literalProposedCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar ∧
      twoMaxOptimalityCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar ∧
      detourOptimalityCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar ∧
      (literalSimpleCut I xBar r x u σ → clusterOptimalCost I Hbar ≤ σ r) ∧
      (scaledSimpleCut I xBar r x u σ → clusterOptimalCost I Hbar ≤ σ r) ∧
      (fachiniArmentanoCut I xBar r x u σ → clusterOptimalCost I Hbar ≤ σ r) ∧
      (literalProposedCut I xBar r x u σ → clusterOptimalCost I Hbar ≤ σ r) ∧
      (twoMaxOptimalityCut I xBar r x u σ → clusterOptimalCost I Hbar ≤ σ r) ∧
      (detourOptimalityCut I xBar r x u σ → clusterOptimalCost I Hbar ≤ σ r) := by
  intro Hbar
  have hIn1 : ∀ i ∈ Hbar, 1 - x i r = 0 := fun i hi ↦ by
    rw [hxEq i, mem_masterCluster_iff.mp hi, sub_self]
  have hOut0 : ∀ i ∈ Finset.univ \ Hbar, x i r = 0 := fun i hi ↦ by
    have hNot : xBar i r ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hi).2 (mem_masterCluster_iff.mpr h1)
    rw [hxEq i, (hxBarBin i).resolve_right hNot]
  have hL : literalSimpleCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar := by
    simp [literalSimpleCutFn, Finset.sum_eq_zero hIn1]
  have hS : scaledSimpleCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar := by
    simp [scaledSimpleCutFn, Finset.sum_eq_zero hIn1]
  have hF : fachiniArmentanoCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar := by
    rw [fachiniArmentanoCutFn_apply,
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hIn1 i hi, zero_mul]]
    ring
  have hP : literalProposedCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar := by
    rw [literalProposedCutFn_apply,
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hIn1 i hi, zero_mul],
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hOut0 i hi, zero_mul]]
    ring
  have hT : twoMaxOptimalityCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar := by
    rw [twoMaxOptimalityCutFn_apply,
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hIn1 i hi, zero_mul]]
    ring
  have hD : detourOptimalityCutFn I Hbar r (x, u) = clusterOptimalCost I Hbar := by
    rw [detourOptimalityCutFn_apply,
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hIn1 i hi, zero_mul],
      Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hOut0 i hi, zero_mul]]
    ring
  exact ⟨hL, hS, hF, hP, hT, hD,
    fun h ↦ hL ▸ h, fun h ↦ hS ▸ h, fun h ↦ hF ▸ h,
    fun h ↦ hP ▸ h, fun h ↦ hT ▸ h, fun h ↦ hD ▸ h⟩

/-- Exclusion of suboptimal master solutions: whenever a binary allocation `xBar` has relaxed trip
cost sum `∑ r, σBar r < ∑ r, clusterOptimalCost I (masterCluster xBar r)`, adding all per-trip
cuts (either `literalProposedCut I xBar r` or `detourOptimalityCut I xBar r`) excludes
`(xBar, uBar, σBar)` and forces every subsequent master-feasible solution `(x, u, y, σ, zMaster)`
repeating `x = xBar` to satisfy
`∑ r, σBar r < ∑ r, clusterOptimalCost I (masterCluster xBar r) ≤ ∑ r, σ r ≤ zMaster`. -/
theorem theorem1_suboptimal_solution_excluded {n : ℕ} (I : RoutingInstance n)
    {xBar : Fin (n + 1) → Fin I.maxTrips → ℝ} (uBar σBar : Fin I.maxTrips → ℝ)
    (hxBarBin : ∀ i r, xBar i r = 0 ∨ xBar i r = 1)
    (hSubopt : ∑ r, σBar r < ∑ r, clusterOptimalCost I (masterCluster xBar r)) :
    (¬ ∀ r, literalProposedCut I xBar r xBar uBar σBar) ∧
      (¬ ∀ r, detourOptimalityCut I xBar r xBar uBar σBar) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible I (Set.range (literalProposedCut I xBar)) x u y σ zMaster →
        x = xBar →
        (∀ r, clusterOptimalCost I (masterCluster xBar r) ≤ σ r) ∧
          ∑ r, clusterOptimalCost I (masterCluster xBar r) ≤ ∑ r, σ r ∧
          ∑ r, σ r ≤ zMaster ∧ ∑ r, σBar r < zMaster) ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible I (Set.range (detourOptimalityCut I xBar)) x u y σ zMaster →
        x = xBar →
        (∀ r, clusterOptimalCost I (masterCluster xBar r) ≤ σ r) ∧
          ∑ r, clusterOptimalCost I (masterCluster xBar r) ≤ ∑ r, σ r ∧
          ∑ r, σ r ≤ zMaster ∧ ∑ r, σBar r < zMaster) := by
  have hExclP : ¬ ∀ r, literalProposedCut I xBar r xBar uBar σBar := fun hAll ↦ by
    have hLe : ∑ r, clusterOptimalCost I (masterCluster xBar r) ≤ ∑ r, σBar r :=
      Finset.sum_le_sum fun r _ ↦
        (optimalityCuts_self_tight I (hxBarBin · r) uBar (fun _ ↦ rfl) σBar).2.2.2.2.2.2.2.2.2.1
          (hAll r)
    linarith
  have hExclD : ¬ ∀ r, detourOptimalityCut I xBar r xBar uBar σBar := fun hAll ↦ by
    have hLe : ∑ r, clusterOptimalCost I (masterCluster xBar r) ≤ ∑ r, σBar r :=
      Finset.sum_le_sum fun r _ ↦
        (optimalityCuts_self_tight I (hxBarBin · r) uBar (fun _ ↦ rfl) σBar).2.2.2.2.2.2.2.2.2.2.2
          (hAll r)
    linarith
  refine ⟨hExclP, hExclD, ?_, ?_⟩
  · rintro x u y σ zMaster ⟨_, hRel, hCuts⟩ hxEq
    subst hxEq
    have hPt : ∀ r, clusterOptimalCost I (masterCluster x r) ≤ σ r := fun r ↦
      (optimalityCuts_self_tight I (hxBarBin · r) u (fun _ ↦ rfl) σ).2.2.2.2.2.2.2.2.2.1
        (hCuts _ ⟨r, rfl⟩)
    have hSum : ∑ r, clusterOptimalCost I (masterCluster x r) ≤ ∑ r, σ r :=
      Finset.sum_le_sum fun r _ ↦ hPt r
    exact ⟨hPt, hSum, hRel.2.2.2.2.2, by linarith [hRel.2.2.2.2.2]⟩
  · rintro x u y σ zMaster ⟨_, hRel, hCuts⟩ hxEq
    subst hxEq
    have hPt : ∀ r, clusterOptimalCost I (masterCluster x r) ≤ σ r := fun r ↦
      (optimalityCuts_self_tight I (hxBarBin · r) u (fun _ ↦ rfl) σ).2.2.2.2.2.2.2.2.2.2.2
        (hCuts _ ⟨r, rfl⟩)
    have hSum : ∑ r, clusterOptimalCost I (masterCluster x r) ≤ ∑ r, σ r :=
      Finset.sum_le_sum fun r _ ↦ hPt r
    exact ⟨hPt, hSum, hRel.2.2.2.2.2, by linarith [hRel.2.2.2.2.2]⟩

end Papers.arxiv_2106_01648
