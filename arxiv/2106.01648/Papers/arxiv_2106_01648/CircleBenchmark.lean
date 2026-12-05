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
public import Papers.arxiv_2106_01648.BendersDecomposition

/-!
# Exact Global and Iteration-1 Master Optima on `circleInstance`

This module evaluates the exact Iteration-1 (cut-free) Logic-Based Benders Decomposition (LBBD)
master problem (`352`, attained uniquely in `(x, u)` at `(circleIter1X, circleIter1U)`) and the
exact global minimum multi-trip routing cost (`optimalRoutingCost circleInstance = 432`) on the
6-node Euclidean benchmark `circleInstance`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_01648.circleIter1U`, `Papers.arxiv_2106_01648.circleIter1X`,
  `Papers.arxiv_2106_01648.circleIter1Y`, `Papers.arxiv_2106_01648.circleIter1Sigma`:
  explicit optimal Iteration-1 master solution and relaxed subtour flows on `circleInstance`.
- `Papers.arxiv_2106_01648.circleInstance_iter1_master_optimal`: exact evaluation (`352`) and
  uniqueness of `(circleIter1X, circleIter1U)` for the cut-free master problem.
- `Papers.arxiv_2106_01648.optimalRoutingCost_circleInstance`: exact global minimum routing
  cost `optimalRoutingCost circleInstance = 432`.

## Source correspondence

- `arXiv:2106.01648v1`, `manuscript.tex`: Section 4.1
  (``) and Section 4.3 (``), quantitative optimality gap and
  exact benchmark analysis.

## Formalization Notes

None (the global and Iteration-1 benchmark evaluations verify the strict separation between the
`352` cut-free master lower bound, the `432` global optimum, and valid optimality cut behavior).
-/

@[expose] public section

namespace Papers.arxiv_2106_01648

/-- Iteration-1 active-trip indicator `![1, 1]` on `circleInstance`. -/
def circleIter1U : Fin 2 → ℝ := ![1, 1]

theorem circleIter1U_def : circleIter1U = (![1, 1] : Fin 2 → ℝ) := rfl

@[simp, grind =]
theorem circleIter1U_apply (r : Fin 2) : circleIter1U r = (![1, 1] : Fin 2 → ℝ) r := rfl

/-- Unique Iteration-1 cut-free optimal master node-to-trip assignment on `circleInstance`,
assigning cluster `{0, 3, 4}` to Trip `0` and cluster `{0, 1, 2, 5}` to Trip `1`. -/
def circleIter1X : Fin 6 → Fin 2 → ℝ :=
  ![![1, 1], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1]]

theorem circleIter1X_def :
    circleIter1X = (![![1, 1], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1]] :
      Fin 6 → Fin 2 → ℝ) :=
  rfl

@[simp, grind =]
theorem circleIter1X_apply (i : Fin 6) (r : Fin 2) :
    circleIter1X i r =
      (![![1, 1], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1]] : Fin 6 → Fin 2 → ℝ) i r :=
  rfl

/-- Iteration-1 optimal relaxed arc flow on `circleInstance`: the 3-cycle `0 → 3 → 4 → 0` (cost
`240`) on Trip `0`, and the subtour pair `0 ↔ 2`, `1 ↔ 5` (cost `112`) on Trip `1`. -/
def circleIter1Y : Fin 6 → Fin 6 → Fin 2 → ℝ := fun i j r ↦
  if r = 0 then if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1 else 0
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then 1 else 0

theorem circleIter1Y_def :
    circleIter1Y = fun i j r ↦
      if r = 0 then if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1 else 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then 1
      else 0 :=
  rfl

@[simp, grind =]
theorem circleIter1Y_apply (i j : Fin 6) (r : Fin 2) :
    circleIter1Y i j r =
      (if r = 0 then if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1 else 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then 1
      else 0) :=
  rfl

/-- Iteration-1 relaxed trip cost vector `![240, 112]` summing to `352`. -/
def circleIter1Sigma : Fin 2 → ℝ := ![240, 112]

theorem circleIter1Sigma_def : circleIter1Sigma = (![240, 112] : Fin 2 → ℝ) := rfl

@[simp, grind =]
theorem circleIter1Sigma_apply (r : Fin 2) :
    circleIter1Sigma r = (![240, 112] : Fin 2 → ℝ) r :=
  rfl

private def circlePiG : Fin 6 → ℝ := ![66, 34, 46, 26, 34, 30]

private def circleExGlobal : Fin 6 → Fin 6 → ℝ :=
  ![![0, 0, 84, 12, 40, 0], ![0, 0, 0, 0, 0, 36], ![84, 0, 0, 12, 0, 0],
    ![12, 0, 12, 0, 0, 0], ![40, 0, 0, 0, 0, 4], ![0, 36, 0, 0, 4, 0]]

private lemma circle_global_dual_bound (i j : Fin 6) (hij : i ≠ j) :
    circlePiG i + circlePiG j - circleExGlobal i j ≤ circleDist i j := by
  rw [circleDist_def]
  fin_cases i <;> fin_cases j <;>
    (try exact (hij rfl).elim) <;> simp [circlePiG, circleExGlobal] <;> norm_num

private lemma circleExGlobal_sum (y : Fin 6 → Fin 6 → Fin 2 → ℝ) :
    ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, circleExGlobal i j * y i j 0 +
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, circleExGlobal i j * y i j 1 =
      84 * (y 0 2 0 + y 2 0 0 + y 0 2 1 + y 2 0 1) +
        40 * (y 0 4 0 + y 4 0 0 + y 0 4 1 + y 4 0 1) +
        36 * (y 1 5 0 + y 5 1 0 + y 1 5 1 + y 5 1 1) +
        12 * (y 0 3 0 + y 3 0 0 + y 0 3 1 + y 3 0 1) +
        12 * (y 2 3 0 + y 3 2 0 + y 2 3 1 + y 3 2 1) +
        4 * (y 4 5 0 + y 5 4 0 + y 4 5 1 + y 5 4 1) := by
  simp [circleExGlobal, Fin.sum_univ_six]; ring

private lemma y_eq_zero_of_x_eq_zero {x : Fin 6 → Fin 2 → ℝ}
    {y : Fin 6 → Fin 6 → Fin 2 → ℝ} {σ : Fin 2 → ℝ} {zMaster : ℝ}
    (hRel : IsRelaxedSubproblemFeasible circleInstance x y σ zMaster)
    {i j : Fin 6} {r : Fin 2} (hZero : x i r = 0 ∨ x j r = 0) : y i j r = 0 := by
  by_cases hij : i = j; · exact hij ▸ hRel.1 i r
  rcases hZero with hi0 | hj0
  · have hOut := hRel.2.2.2.1 i r; rw [hi0] at hOut
    linarith [Finset.single_le_sum (fun k _ ↦ (hRel.2.1 i k r).1)
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), (hRel.2.1 i j r).1]
  · have hIn := hRel.2.2.1 j r; rw [hj0] at hIn
    linarith [Finset.single_le_sum (fun k _ ↦ (hRel.2.1 k j r).1)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), (hRel.2.1 i j r).1]

private lemma dual_bound_circleTrip {x : Fin 6 → Fin 2 → ℝ}
    {y : Fin 6 → Fin 6 → Fin 2 → ℝ} {σ : Fin 2 → ℝ} {zMaster : ℝ}
    (hRel : IsRelaxedSubproblemFeasible circleInstance x y σ zMaster)
    (r : Fin 2) (π : Fin 6 → ℝ) (ex : Fin 6 → Fin 6 → ℝ)
    (hDual : ∀ i j : Fin 6, i ≠ j → π i + π j - ex i j ≤ circleDist i j) :
    2 * ∑ i : Fin 6, π i * x i r -
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, ex i j * y i j r ≤ σ r := by
  have hPt : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (π i + π j - ex i j) * y i j r ≤
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, circleDist i j * y i j r :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (hDual i j (Finset.mem_erase.mp hj).1.symm) (hRel.2.1 i j r).1
  have hSum1 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, π i * y i j r =
      ∑ i : Fin 6, π i * x i r :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hRel.2.2.2.1 i r]
  have hSum2 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, π j * y i j r =
      ∑ j : Fin 6, π j * x j r := by
    rw [show ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, π j * y i j r =
        ∑ i : Fin 6, ∑ j : Fin 6, π j * y i j r from Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hRel.1 i r, mul_zero, sub_zero],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.mul_sum]; congr 1
      rw [← hRel.2.2.1 j r, Finset.sum_erase_eq_sub (Finset.mem_univ j), hRel.1 j r, sub_zero]
  have hExpand : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, (π i + π j - ex i j) * y i j r =
      2 * ∑ i : Fin 6, π i * x i r -
        ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, ex i j * y i j r := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith
  have hCostLe : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, circleDist i j * y i j r ≤ σ r :=
    hRel.2.2.2.2.1 r
  linarith

private lemma circleMaster_basic {x : Fin 6 → Fin 2 → ℝ} {u : Fin 2 → ℝ}
    (hM : IsMasterAssignment circleInstance x u) :
    u = circleIter1U ∧ x 0 0 = 1 ∧ x 0 1 = 1 ∧ (∀ c : Fin 6, c ≠ 0 → x c 0 + x c 1 = 1) ∧
      x 1 0 + x 2 0 + x 3 0 + x 4 0 + x 5 0 ≤ 10 / 3 ∧
      x 1 1 + x 2 1 + x 3 1 + x 4 1 + x 5 1 ≤ 10 / 3 ∧ x 2 0 ≤ x 1 0 ∧ x 5 0 ≤ x 3 0 := by
  have hPart : ∀ c : Fin 6, c ≠ 0 → x c 0 + x c 1 = 1 := fun c hc ↦ by
    have h : ∑ r : Fin 2, x c r = 1 := hM.2.2.2.2.1 c (mem_customerFinset_iff.mpr hc)
    simpa [Fin.sum_univ_two] using h
  have hCap : ∀ r : Fin 2, 30 * (x 1 r + x 2 r + x 3 r + x 4 r + x 5 r) ≤ 100 * u r := fun r ↦ by
    have h := hM.2.2.2.2.2.1 r
    rw [customerFinset_def, circleInstance_demand, circleInstance_capacity] at h
    simp only [Fin.sum_univ_six, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 6)),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have hCap0 := hCap 0; have hCap1 := hCap 1
  have hu0Le : u 0 ≤ 1 := by rcases hM.2.1 (0 : Fin 2) with h | h <;> linarith
  have hu1Le : u 1 ≤ 1 := by rcases hM.2.1 (1 : Fin 2) with h | h <;> linarith
  have := hPart 1 (by decide); have := hPart 2 (by decide); have := hPart 3 (by decide)
  have := hPart 4 (by decide); have := hPart 5 (by decide)
  have hu1Eq : u 1 = 1 := by
    rcases hM.2.1 (1 : Fin 2) with h0 | h1' <;> [exfalso; exact h1']; linarith
  have hu0Eq : u 0 = 1 := by linarith [hM.2.2.2.2.2.2.1 (0 : Fin 2) (1 : Fin 2) (by decide)]
  have huEq : u = circleIter1U := by ext r; fin_cases r <;> [exact hu0Eq; exact hu1Eq]
  have hPrec12 : x 2 0 ≤ x 1 0 := by
    have h : x 2 0 ≤ ∑ k ∈ (Finset.univ : Finset (Fin 2)).filter (· ≤ 0), x 1 k :=
      hM.2.2.2.2.2.2.2 2 (by decide) 1 (by decide) (0 : Fin 2)
    rw [Finset.sum_filter, Fin.sum_univ_two] at h; simpa using h
  have hPrec35 : x 5 0 ≤ x 3 0 := by
    have h : x 5 0 ≤ ∑ k ∈ (Finset.univ : Finset (Fin 2)).filter (· ≤ 0), x 3 k :=
      hM.2.2.2.2.2.2.2 5 (by decide) 3 (by decide) (0 : Fin 2)
    rw [Finset.sum_filter, Fin.sum_univ_two] at h; simpa using h
  exact ⟨huEq, (hM.2.2.1 (0 : Fin 2)).trans hu0Eq, (hM.2.2.1 (1 : Fin 2)).trans hu1Eq,
    hPart, by linarith, by linarith, hPrec12, hPrec35⟩

/-- Exact evaluation and uniqueness of the Iteration-1 (cut-free) LBBD master problem on
`circleInstance`: minimum value `352`, attained uniquely at `(circleIter1X, circleIter1U)`. -/
theorem circleInstance_iter1_master_optimal :
    IsMasterWithCutsFeasible circleInstance ∅ circleIter1X circleIter1U circleIter1Y
        circleIter1Sigma 352 ∧
      (∀ x u y σ zMaster,
        IsMasterWithCutsFeasible circleInstance ∅ x u y σ zMaster → 352 ≤ zMaster) ∧
      ∀ x u y σ,
        IsMasterWithCutsFeasible circleInstance ∅ x u y σ 352 →
          x = circleIter1X ∧ u = circleIter1U := by
  have hFeas0 : IsMasterWithCutsFeasible circleInstance ∅ circleIter1X circleIter1U circleIter1Y
      circleIter1Sigma 352 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ h ↦ False.elim h⟩
    · intro i (r : Fin 2); fin_cases i <;> fin_cases r <;> simp [circleIter1X]
    · intro (r : Fin 2); fin_cases r <;> simp [circleIter1U]
    · intro (r : Fin 2); fin_cases r <;> simp [circleIter1X, circleIter1U]
    · intro i (r : Fin 2); fin_cases i <;> fin_cases r <;> simp [circleIter1X, circleIter1U]
    · intro i hi; change ∑ r : Fin 2, circleIter1X i r = 1
      rw [mem_customerFinset_iff] at hi; fin_cases i <;> simp_all [circleIter1X]
    · intro (r : Fin 2)
      rw [customerFinset_def, circleInstance_demand, circleInstance_capacity]
      fin_cases r <;> simp [circleIter1X, circleIter1U, Fin.sum_univ_six] <;> norm_num
    · intro (r' : Fin 2) (r : Fin 2) hlt; fin_cases r' <;> fin_cases r <;> simp_all [circleIter1U]
    · intro s _ e hes (r : Fin 2)
      rw [circleInstance_andPred, mem_andPredOfPM_iff, circlePM_apply] at hes
      have hCases : (e = 1 ∧ s = 2) ∨ (e = 3 ∧ s = 5) := by
        by_contra hNot; simp [hNot] at hes
      change circleIter1X s r ≤
        ∑ k ∈ (Finset.univ : Finset (Fin 2)).filter (· ≤ r), circleIter1X e k
      rw [Finset.sum_filter, Fin.sum_univ_two]
      rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases r <;> simp [circleIter1X]
    · intro i (r : Fin 2); fin_cases i <;> fin_cases r <;> simp [circleIter1Y]
    · intro i j (r : Fin 2); dsimp [circleIter1Y]; split_ifs <;> constructor <;> norm_num
    · intro j (r : Fin 2); fin_cases j <;> fin_cases r <;> simp [circleIter1Y, circleIter1X]
    · intro i (r : Fin 2); fin_cases i <;> fin_cases r <;> simp [circleIter1Y, circleIter1X]
    · intro (r : Fin 2)
      rw [circleInstance_cost, circleDist_def]
      fin_cases r <;> simp [circleIter1Y, circleIter1Sigma, Fin.sum_univ_six] <;> norm_num
    · change ∑ r : Fin 2, circleIter1Sigma r ≤ 352; simp [circleIter1Sigma]; norm_num
  have hMain : ∀ (x : Fin 6 → Fin 2 → ℝ) (u : Fin 2 → ℝ)
      (y : Fin 6 → Fin 6 → Fin 2 → ℝ) (σ : Fin 2 → ℝ) (zMaster : ℝ),
      IsMasterWithCutsFeasible circleInstance ∅ x u y σ zMaster →
        352 ≤ zMaster ∧ (zMaster = 352 → x = circleIter1X ∧ u = circleIter1U) := by
    intro x u y σ zMaster ⟨hM, hRel, _⟩
    obtain ⟨huEq, hx00, hx01, hPart, hSum0, hSum1, hPrec12, hPrec35⟩ := circleMaster_basic hM
    have hZ : σ 0 + σ 1 ≤ zMaster := by
      have h : ∑ r : Fin 2, σ r ≤ zMaster := hRel.2.2.2.2.2; simpa [Fin.sum_univ_two] using h
    have hBin : ∀ c : Fin 6, x c 0 = 0 ∨ x c 0 = 1 := fun c ↦ hM.1 c (0 : Fin 2)
    have := hPart 1 (by decide); have := hPart 2 (by decide); have := hPart 3 (by decide)
    have := hPart 4 (by decide); have := hPart 5 (by decide)
    have hDiffTrip : (x 1 0 = 0 ∨ x 5 0 = 0) → (x 1 1 = 0 ∨ x 5 1 = 0) → 356 ≤ zMaster := by
      intro hZ0 hZ1
      let ex32 : Fin 6 → Fin 6 → ℝ := fun i j ↦
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) then 32 else 0
      have hDual32 : ∀ i j : Fin 6, i ≠ j → (30 : ℝ) + 30 - ex32 i j ≤ circleDist i j := by
        intro i j hij; rw [circleDist_def]; fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;> simp [ex32] <;> norm_num
      have hD0 := dual_bound_circleTrip hRel 0 (fun _ ↦ 30) ex32 hDual32
      have hD1 := dual_bound_circleTrip hRel 1 (fun _ ↦ 30) ex32 hDual32
      have hy02 : ∀ r : Fin 2, y 0 2 r ≤ x 2 r ∧ y 2 0 r ≤ x 2 r := fun r ↦
        ⟨by rw [← hRel.2.2.1 2 r]
            exact Finset.single_le_sum (fun k _ ↦ (hRel.2.1 k 2 r).1) (by decide),
         by rw [← hRel.2.2.2.1 2 r]
            exact Finset.single_le_sum (fun k _ ↦ (hRel.2.1 2 k r).1) (by decide)⟩
      rw [show ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, ex32 i j * y i j 0 =
          32 * (y 0 2 0 + y 2 0 0) by
        simp [ex32, Fin.sum_univ_six, y_eq_zero_of_x_eq_zero hRel hZ0,
          y_eq_zero_of_x_eq_zero hRel hZ0.symm]; ring] at hD0
      rw [show ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, ex32 i j * y i j 1 =
          32 * (y 0 2 1 + y 2 0 1) by
        simp [ex32, Fin.sum_univ_six, y_eq_zero_of_x_eq_zero hRel hZ1,
          y_eq_zero_of_x_eq_zero hRel hZ1.symm]; ring] at hD1
      simp only [Fin.sum_univ_six] at hD0 hD1
      linarith [(hy02 0).1, (hy02 0).2, (hy02 1).1, (hy02 1).2]
    rcases hBin 1 with hx10_0 | hx10_1 <;> rcases hBin 5 with hx50_0 | hx50_1
    · have hx11 : x 1 1 = 1 := by linarith
      have hx51 : x 5 1 = 1 := by linarith
      have hx20 : x 2 0 = 0 := by rcases hBin 2 with h | h <;> linarith
      have hx21 : x 2 1 = 1 := by linarith
      have hx31 : x 3 1 = 0 := by
        rcases hM.1 3 (1 : Fin 2) with h | h; · exact h
        exfalso; linarith [hM.nonneg_x 4 (1 : Fin 2)]
      have hx41 : x 4 1 = 0 := by
        rcases hM.1 4 (1 : Fin 2) with h | h; · exact h
        exfalso; linarith [hM.nonneg_x 3 (1 : Fin 2)]
      have hx30 : x 3 0 = 1 := by linarith
      have hx40 : x 4 0 = 1 := by linarith
      have hxEq : x = circleIter1X := by
        ext i r; fin_cases i <;> fin_cases r <;>
          first | exact hx00 | exact hx01 | exact hx10_0 | exact hx11 | exact hx20 | exact hx21 |
            exact hx30 | exact hx31 | exact hx40 | exact hx41 | exact hx50_0 | exact hx51
      have hD0 := dual_bound_circleTrip hRel 0 ![20, -20, 0, 60, 40, -20] (fun _ _ ↦ 0) (by
        intro i j hij; rw [circleDist_def]; fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;> simp <;> norm_num)
      have hD1 := dual_bound_circleTrip hRel 1 ![14, 14, 14, 14, 14, 14] (fun _ _ ↦ 0) (by
        intro i j hij; rw [circleDist_def]; fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;> simp <;> norm_num)
      rw [hxEq] at hD0 hD1
      simp only [circleIter1X, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_mul, Finset.sum_const_zero, sub_zero] at hD0 hD1
      exact ⟨by linarith, fun _ ↦ ⟨hxEq, huEq⟩⟩
    · have := hDiffTrip (Or.inl hx10_0) (Or.inr (by linarith))
      exact ⟨by linarith, fun _ ↦ by exfalso; linarith⟩
    · have := hDiffTrip (Or.inr hx50_0) (Or.inl (by linarith))
      exact ⟨by linarith, fun _ ↦ by exfalso; linarith⟩
    · have hx30 : x 3 0 = 1 := by rcases hBin 3 with h | h <;> linarith
      have hx20 : x 2 0 = 0 := by
        rcases hBin 2 with h | h; · exact h
        exfalso; linarith [hM.nonneg_x 4 (0 : Fin 2)]
      have hx40 : x 4 0 = 0 := by
        rcases hBin 4 with h | h; · exact h
        exfalso; linarith [hM.nonneg_x 2 (0 : Fin 2)]
      have hx11 : x 1 1 = 0 := by linarith
      have hx21 : x 2 1 = 1 := by linarith
      have hx31 : x 3 1 = 0 := by linarith
      have hx41 : x 4 1 = 1 := by linarith
      have hx51 : x 5 1 = 0 := by linarith
      have hD0 := dual_bound_circleTrip hRel 0 ![44, 16, -16, 36, 16, 12] (fun _ _ ↦ 0) (by
        intro i j hij; rw [circleDist_def]; fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;> simp <;> norm_num)
      have hD1 := dual_bound_circleTrip hRel 1 ![4, 4, 24, 4, 56, 4] (fun _ _ ↦ 0) (by
        intro i j hij; rw [circleDist_def]; fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;> simp <;> norm_num)
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, Finset.sum_const_zero, sub_zero, hx00, hx10_1, hx20, hx30, hx40, hx50_1] at hD0
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, Finset.sum_const_zero, sub_zero, hx01, hx11, hx21, hx31, hx41, hx51] at hD1
      exact ⟨by linarith, fun _ ↦ by exfalso; linarith⟩
  exact ⟨hFeas0, fun x u y σ z h ↦ (hMain x u y σ z h).1,
    fun x u y σ h ↦ (hMain x u y σ 352 h).2 rfl⟩

private lemma circle_subtour_023_outside_zero {x : Fin 6 → Fin 2 → ℝ} {u : Fin 2 → ℝ}
    {y : Fin 6 → Fin 6 → Fin 2 → ℝ} {σ : Fin 2 → ℝ} {zMaster : ℝ} {r : Fin 2}
    (hM : IsMasterAssignment circleInstance x u)
    (hRel : IsRelaxedSubproblemFeasible circleInstance x y σ zMaster)
    (hx0r : x 0 r = 1) (hx2r : x 2 r = 1) (hx3r : x 3 r = 1)
    (hCapR : x 1 r + x 2 r + x 3 r + x 4 r + x 5 r ≤ 10 / 3)
    (hy02 : y 0 2 r + y 2 0 r = 1) (hy03 : y 0 3 r + y 3 0 r = 1) (hy23 : y 2 3 r + y 3 2 r = 1) :
    x 1 r = 0 ∧ x 4 r = 0 ∧ x 5 r = 0 := by
  have hInSix : ∀ j : Fin 6, y 0 j r + y 1 j r + y 2 j r + y 3 j r + y 4 j r + y 5 j r = x j r :=
    fun j ↦ by
      have h : ∑ i : Fin 6, y i j r - y j j r = x j r := by
        simpa [Finset.sum_erase_eq_sub (Finset.mem_univ j)] using hRel.2.2.1 j r
      rw [hRel.1 j r, sub_zero, Fin.sum_univ_six] at h; linarith
  have hOutSix : ∀ i : Fin 6, y i 0 r + y i 1 r + y i 2 r + y i 3 r + y i 4 r + y i 5 r = x i r :=
    fun i ↦ by
      have h : ∑ j : Fin 6, y i j r - y i i r = x i r := by
        simpa [Finset.sum_erase_eq_sub (Finset.mem_univ i)] using hRel.2.2.2.1 i r
      rw [hRel.1 i r, sub_zero, Fin.sum_univ_six] at h; linarith
  have hIn0 := hInSix 0; have hIn2 := hInSix 2; have hIn3 := hInSix 3
  rw [hx0r] at hIn0; rw [hx2r] at hIn2; rw [hx3r] at hIn3
  have := hRel.1 0 r; have := hRel.1 2 r; have := hRel.1 3 r
  have hNN : ∀ a b : Fin 6, 0 ≤ y a b r := fun a b ↦ (hRel.2.1 a b r).1
  have := hNN 1 0; have := hNN 4 0; have := hNN 5 0
  have := hNN 1 2; have := hNN 4 2; have := hNN 5 2
  have := hNN 1 3; have := hNN 4 3; have := hNN 5 3
  have hOutZ : ∀ c : Fin 6, c = 1 ∨ c = 4 ∨ c = 5 → x c r = 0 := fun c hc ↦ by
    rcases hM.1 c r with hc0 | hc1; · exact hc0
    exfalso; have hOutC := hOutSix c; rw [hc1] at hOutC
    rcases hc with rfl | rfl | rfl
    · have hx40 : x 4 r = 0 := (hM.1 4 r).resolve_right fun _ ↦ by linarith [hM.nonneg_x 5 r]
      have hx50 : x 5 r = 0 := (hM.1 5 r).resolve_right fun _ ↦ by linarith [hM.nonneg_x 4 r]
      linarith [hRel.1 1 r, y_eq_zero_of_x_eq_zero hRel (i := 1) (Or.inr hx40),
        y_eq_zero_of_x_eq_zero hRel (i := 1) (Or.inr hx50)]
    · have hx10 : x 1 r = 0 := (hM.1 1 r).resolve_right fun _ ↦ by linarith [hM.nonneg_x 5 r]
      have hx50 : x 5 r = 0 := (hM.1 5 r).resolve_right fun _ ↦ by linarith [hM.nonneg_x 1 r]
      linarith [hRel.1 4 r, y_eq_zero_of_x_eq_zero hRel (i := 4) (Or.inr hx10),
        y_eq_zero_of_x_eq_zero hRel (i := 4) (Or.inr hx50)]
    · have hx10 : x 1 r = 0 := (hM.1 1 r).resolve_right fun _ ↦ by linarith [hM.nonneg_x 4 r]
      have hx40 : x 4 r = 0 := (hM.1 4 r).resolve_right fun _ ↦ by linarith [hM.nonneg_x 1 r]
      linarith [hRel.1 5 r, y_eq_zero_of_x_eq_zero hRel (i := 5) (Or.inr hx10),
        y_eq_zero_of_x_eq_zero hRel (i := 5) (Or.inr hx40)]
  exact ⟨hOutZ 1 (Or.inl rfl), hOutZ 4 (Or.inr (Or.inl rfl)), hOutZ 5 (Or.inr (Or.inr rfl))⟩

/-- Exact global minimum routing cost `optimalRoutingCost circleInstance = 432` on the 6-node
`circleInstance` benchmark. -/
theorem optimalRoutingCost_circleInstance : optimalRoutingCost circleInstance = 432 := by
  have hCirc := isFeasibleSchedule_circleSchedule.2
  refine le_antisymm (hCirc.2 ▸ optimalRoutingCost_le_of_feasible hCirc.1) ?_
  refine le_optimalRoutingCost ⟨circleSchedule, hCirc.1⟩
    fun (trips : Fin 2 → List (Fin 6)) hFeas ↦ ?_
  obtain ⟨_, _, ⟨hM, _, _⟩, _, hTour⟩ :=
    schedule_induces_masterWithCutsFeasible (I := circleInstance) (cuts := ∅)
      (fun _ h ↦ False.elim h) hFeas
  let x : Fin 6 → Fin 2 → ℝ := scheduleAssignment trips
  let y : Fin 6 → Fin 6 → Fin 2 → ℝ := fun i j r ↦ tourFlow (trips r) i j
  let σ : Fin 2 → ℝ := fun r ↦ tripCost circleDist (trips r)
  change IsMasterAssignment circleInstance x (scheduleTripActive trips) at hM
  change ∀ r : Fin 2, IsClusterTour circleInstance (masterCluster x r) (trips r) at hTour
  have hFP := fun r : Fin 2 ↦ tourFlow_props (hTour r)
  have hRel : IsRelaxedSubproblemFeasible circleInstance x y σ
      (scheduleCost circleInstance.cost trips) :=
    ⟨fun i (r : Fin 2) ↦ (hFP r).1.1 i, fun i j (r : Fin 2) ↦ (hFP r).1.2.1 i j,
      fun j (r : Fin 2) ↦ ((hFP r).1.2.2.1 j).trans (hM.apply_eq_ite_mem_masterCluster j r).symm,
      fun i (r : Fin 2) ↦ ((hFP r).1.2.2.2 i).trans (hM.apply_eq_ite_mem_masterCluster i r).symm,
      fun (r : Fin 2) ↦ (hFP r).2.2.le, le_rfl⟩
  obtain ⟨_, hx00, hx01, hPart, hSum0, hSum1, hPrec12, hPrec35⟩ := circleMaster_basic hM
  have hUniqTrip : ∀ {c : Fin 6} {r₁ r₂ : Fin 2}, c ≠ 0 → x c r₁ = 1 → x c r₂ = 1 → r₁ = r₂ := by
    intro c r₁ r₂ hc h1 h2; have := hPart c hc
    rcases Fin.exists_fin_two.mp ⟨r₁, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨r₂, rfl⟩ with rfl | rfl <;> first | rfl | (exfalso; linarith)
  have hCard3 : ∀ r : Fin 2, 3 ≤ (masterCluster x r).card := fun r ↦ by
    have := hPart 1 (by decide); have := hPart 2 (by decide); have := hPart 3 (by decide)
    have := hPart 4 (by decide); have := hPart 5 (by decide)
    have hSumInt : x 1 0 + x 2 0 + x 3 0 + x 4 0 + x 5 0 = 2 ∨
        x 1 0 + x 2 0 + x 3 0 + x 4 0 + x 5 0 = 3 := by
      rcases hM.1 1 (0 : Fin 2) with h | h <;> rcases hM.1 2 (0 : Fin 2) with h | h <;>
        rcases hM.1 3 (0 : Fin 2) with h | h <;> rcases hM.1 4 (0 : Fin 2) with h | h <;>
        rcases hM.1 5 (0 : Fin 2) with h | h <;> first | left; linarith | right; linarith
    have hSumR : ∑ i : Fin 6, x i r ≥ 3 := by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp only [Fin.sum_univ_six] <;>
        (rcases hSumInt with hS | hS <;> linarith)
    have hEqCard : ((masterCluster x r).card : ℝ) = ∑ i : Fin 6, x i r := by
      rw [Finset.sum_congr rfl fun i _ ↦ hM.apply_eq_ite_mem_masterCluster i r]
      simp [masterCluster_def]
    exact_mod_cast (show (3 : ℝ) ≤ (masterCluster x r).card by linarith)
  have hBinY : ∀ (r : Fin 2) a b, y a b r = 0 ∨ y a b r = 1 := fun r a b ↦ (hFP r).2.1 a b
  have hNo2Cycle : ∀ r : Fin 2, ∀ i j : Fin 6, i ≠ j → y i j r + y j i r ≤ 1 :=
    fun r i j hij ↦ tourFlow_no_two_cycle (hCard3 r) (hTour r) hij
  let e : Fin 6 → Fin 6 → ℝ := fun i j ↦ y i j 0 + y j i 0 + y i j 1 + y j i 1
  have heBin : ∀ i j : Fin 6, i ≠ j → j ≠ 0 → (e i j = 0 ∨ e i j = 1) := fun i j hij hj0 ↦ by
    have := hPart j hj0
    rcases hM.1 j (0 : Fin 2) with hxj0 | hxj1
    · have : e i j = y i j 1 + y j i 1 := by
        dsimp [e]; linarith [y_eq_zero_of_x_eq_zero hRel (i := i) (Or.inr hxj0),
          y_eq_zero_of_x_eq_zero hRel (j := i) (Or.inl hxj0)]
      have := hNo2Cycle 1 i j hij
      rcases hBinY 1 i j with a | a <;> rcases hBinY 1 j i with b | b <;>
        [left; right; right; exfalso] <;> linarith
    · have hxj1_0 : x j 1 = 0 := by linarith
      have : e i j = y i j 0 + y j i 0 := by
        dsimp [e]; linarith [y_eq_zero_of_x_eq_zero hRel (i := i) (Or.inr hxj1_0),
          y_eq_zero_of_x_eq_zero hRel (j := i) (Or.inl hxj1_0)]
      have := hNo2Cycle 0 i j hij
      rcases hBinY 0 i j with a | a <;> rcases hBinY 0 j i with b | b <;>
        [left; right; right; exfalso] <;> linarith
  have hNoPart23 : ∀ r : Fin 2, ¬(x 1 r = 1 ∧ x 4 r = 1 ∧ x 5 r = 1) := by
    rintro r ⟨h1r, h4r, h5r⟩
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · have h2r : x 2 0 = 0 := (hM.1 2 (0 : Fin 2)).resolve_right fun _ ↦
        by linarith [hM.nonneg_x 3 (0 : Fin 2)]
      have h3r : x 3 0 = 0 := (hM.1 3 (0 : Fin 2)).resolve_right fun _ ↦
        by linarith [hM.nonneg_x 2 (0 : Fin 2)]
      linarith
    · have h2r : x 2 1 = 0 := (hM.1 2 (1 : Fin 2)).resolve_right fun _ ↦
        by linarith [hM.nonneg_x 3 (1 : Fin 2)]
      linarith [hPart 1 (by decide), hPart 2 (by decide)]
  have hEdgeImpSame : ∀ (i j : Fin 6), i ≠ j → e i j = 1 →
      ∃ r : Fin 2, x i r = 1 ∧ x j r = 1 ∧ y i j r + y j i r = 1 := by
    intro i j hij he1; by_contra hNo; push Not at hNo
    have hZero : ∀ r : Fin 2, y i j r + y j i r = 0 := fun r ↦ by
      rcases hM.1 i r with hi0 | hi1
      · simp [y_eq_zero_of_x_eq_zero hRel (Or.inl hi0), y_eq_zero_of_x_eq_zero hRel (Or.inr hi0)]
      · rcases hM.1 j r with hj0 | hj1
        · simp [y_eq_zero_of_x_eq_zero hRel (Or.inr hj0), y_eq_zero_of_x_eq_zero hRel (Or.inl hj0)]
        · have := hNo2Cycle r i j hij; have hNe := hNo r hi1 hj1
          rcases hBinY r i j with a | a <;> rcases hBinY r j i with b | b <;>
            [linarith; exact (hNe (by linarith)).elim; exact (hNe (by linarith)).elim; linarith]
    have := hZero 0; have := hZero 1; dsimp [e] at he1; linarith
  have hExcl15_45 : ¬(e 1 5 = 1 ∧ e 4 5 = 1) := by
    rintro ⟨h15, h45⟩
    obtain ⟨r₁, hx1, hx5₁, _⟩ := hEdgeImpSame 1 5 (by decide) h15
    obtain ⟨r₂, hx4, hx5₂, _⟩ := hEdgeImpSame 4 5 (by decide) h45
    exact hNoPart23 r₁ ⟨hx1, hUniqTrip (by decide) hx5₂ hx5₁ ▸ hx4, hx5₁⟩
  have hExcl023 : ¬(e 0 2 = 1 ∧ e 0 3 = 1 ∧ e 2 3 = 1) := by
    rintro ⟨h02, h03, h23⟩
    obtain ⟨r, hx2r, hx3r, hy23⟩ := hEdgeImpSame 2 3 (by decide) h23
    obtain ⟨r₀₂, _, hx2', hy02⟩ := hEdgeImpSame 0 2 (by decide) h02
    obtain ⟨r₀₃, _, hx3', hy03⟩ := hEdgeImpSame 0 3 (by decide) h03
    rw [hUniqTrip (by decide) hx2' hx2r] at hy02; rw [hUniqTrip (by decide) hx3' hx3r] at hy03
    have hx0r : x 0 r = 1 := by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with hr | hr <;> [rw [hr]; rw [hr]] <;> assumption
    have hCapR : x 1 r + x 2 r + x 3 r + x 4 r + x 5 r ≤ 10 / 3 := by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with hr | hr <;> [rw [hr]; rw [hr]] <;> assumption
    obtain ⟨hx1, hx4, hx5⟩ :=
      circle_subtour_023_outside_zero hM hRel hx0r hx2r hx3r hCapR hy02 hy03 hy23
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · exact hNoPart23 1 ⟨by linarith [hPart 1 (by decide)],
        by linarith [hPart 4 (by decide)], by linarith [hPart 5 (by decide)]⟩
    · exact hNoPart23 0 ⟨by linarith [hPart 1 (by decide)],
        by linarith [hPart 4 (by decide)], by linarith [hPart 5 (by decide)]⟩
  have hDG0 := dual_bound_circleTrip hRel 0 circlePiG circleExGlobal circle_global_dual_bound
  have hDG1 := dual_bound_circleTrip hRel 1 circlePiG circleExGlobal circle_global_dual_bound
  have hPiSum : 2 * ∑ i : Fin 6, circlePiG i * x i 0 +
      2 * ∑ i : Fin 6, circlePiG i * x i 1 = 604 := by
    simp only [circlePiG, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith [hx00, hx01, hPart 1 (by decide), hPart 2 (by decide), hPart 3 (by decide),
      hPart 4 (by decide), hPart 5 (by decide)]
  have hExSum : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, circleExGlobal i j * y i j 0 +
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, circleExGlobal i j * y i j 1 =
      84 * e 0 2 + 40 * e 0 4 + 36 * e 1 5 + 12 * e 0 3 + 12 * e 2 3 + 4 * e 4 5 :=
    circleExGlobal_sum y
  have heBnd : ∀ i j : Fin 6, i ≠ j → j ≠ 0 → 0 ≤ e i j ∧ e i j ≤ 1 := fun i j hij hj0 ↦ by
    rcases heBin i j hij hj0 with h | h <;> rw [h] <;> constructor <;> norm_num
  have hExLe172 :
      84 * e 0 2 + 40 * e 0 4 + 36 * e 1 5 + 12 * e 0 3 + 12 * e 2 3 + 4 * e 4 5 ≤ 172 := by
    have := heBnd 0 2 (by decide) (by decide); have := heBnd 0 4 (by decide) (by decide)
    have := heBnd 0 3 (by decide) (by decide); have := heBnd 2 3 (by decide) (by decide)
    have := heBnd 4 5 (by decide) (by decide)
    rcases heBin 1 5 (by decide) (by decide) with h15 | h15
    · linarith
    · have : e 4 5 = 0 := (heBin 4 5 (by decide) (by decide)).resolve_right
        fun h1 ↦ hExcl15_45 ⟨h15, h1⟩
      rcases heBin 0 2 (by decide) (by decide) with h02 | h02; · linarith
      have : e 0 3 + e 2 3 ≤ 1 := by
        rcases heBin 0 3 (by decide) (by decide) with a | a <;>
          rcases heBin 2 3 (by decide) (by decide) with b | b <;>
          [linarith; linarith; linarith; exact (hExcl023 ⟨h02, a, b⟩).elim]
      linarith
  have hComb : 432 ≤ σ 0 + σ 1 := by
    have hAdd := add_le_add hDG0 hDG1; rw [sub_add_sub_comm, hPiSum, hExSum] at hAdd; linarith
  have hSchedEq : σ 0 + σ 1 = scheduleCost circleInstance.cost trips := by
    change σ 0 + σ 1 = ∑ r : Fin 2, tripCost circleDist (trips r); rw [Fin.sum_univ_two]
  exact hSchedEq ▸ hComb

end Papers.arxiv_2106_01648
