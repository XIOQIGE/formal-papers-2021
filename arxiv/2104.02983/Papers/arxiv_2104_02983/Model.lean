module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen,
   Anh N. Ta, Mong H. Nguyen, "Optimal fire allocation in a combat model of mixed NCW type",
   arXiv:2104.02983, https://arxiv.org/abs/2104.02983. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2104_02983.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Mixed Network-Centric Warfare Lanchester Combat Model

Properties, Cauchy–Lipschitz uniqueness, local $C^1$ existence, and closed-form pure-strategy
solutions for the nonlinear Lanchester combat model of mixed Network-Centric Warfare (NCW) type
from `BvsARN.tex` (Sections 2.1–2.2).
-/

@[expose] public section

namespace Papers.arxiv_2104_02983

/-! ### Simplex and Pure-Allocation Lemmas -/

theorem allocR_def : allocR = ![1, 0, 0] := rfl
theorem allocN_def : allocN = ![0, 1, 0] := rfl
theorem allocA_def : allocA = ![0, 0, 1] := rfl

theorem admissibleAllocations_def :
    admissibleAllocations =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ)) :=
  rfl

/-- Characterization of `admissibleAllocations` as `{π : Fin 3 → ℝ | (∀ i, π i ∈ [0, 1]) ∧`
`∑ i, π i = 1}`. -/
theorem admissibleAllocations_eq_setOf :
    admissibleAllocations = {π : Fin 3 → ℝ | (∀ i, π i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, π i = 1} := by
  ext π
  exact mem_admissibleAllocations_iff

/-- The pure allocation `allocR` is admissible. -/
theorem allocR_mem_admissibleAllocations : allocR ∈ admissibleAllocations := by
  rw [mem_admissibleAllocations_iff_nonneg]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [allocR_def]
  · simp [Fin.sum_univ_three, allocR_def]

/-- The pure allocation `allocN` is admissible. -/
theorem allocN_mem_admissibleAllocations : allocN ∈ admissibleAllocations := by
  rw [mem_admissibleAllocations_iff_nonneg]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [allocN_def]
  · simp [Fin.sum_univ_three, allocN_def]

/-- The pure allocation `allocA` is admissible. -/
theorem allocA_mem_admissibleAllocations : allocA ∈ admissibleAllocations := by
  rw [mem_admissibleAllocations_iff_nonneg]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [allocA_def]
  · simp [Fin.sum_univ_three, allocA_def]

/-! ### Attrition and Threatening-Rate Lemmas -/

/-- Nonnegativity of `attritionFunc` when `0 \le \alpha_d \le \alpha_c`, `0 < N_0`, and `0 \le N`.
-/
theorem attritionFunc_nonneg {αd αc N₀ N : ℝ}
    (hαd : 0 ≤ αd) (hα : αd ≤ αc) (hN₀ : 0 < N₀) (hN : 0 ≤ N) :
    0 ≤ attritionFunc αd αc N₀ N := by
  rw [attritionFunc_def]
  exact add_nonneg hαd (mul_nonneg (sub_nonneg.mpr hα) (div_nonneg hN hN₀.le))

theorem threatRates_def (αd αc βR βN βA γA R₀ N₀ : ℝ) :
    threatRates αd αc βR βN βA γA R₀ N₀ =
      ![threatRateR αc βR, threatRateN αd αc βN R₀ N₀, threatRateA γA βA] :=
  rfl

/-- Nonnegativity of all coordinates of `threatRates` under standard parameter sign conditions. -/
theorem threatRates_nonneg {αd αc βR βN βA γA R₀ N₀ : ℝ}
    (hαc : 0 ≤ αc) (hα : αd ≤ αc) (hβR : 0 ≤ βR) (hβN : 0 ≤ βN)
    (hβA : 0 ≤ βA) (hγA : 0 ≤ γA) (hR₀ : 0 ≤ R₀) (hN₀ : 0 < N₀) (i : Fin 3) :
    0 ≤ threatRates αd αc βR βN βA γA R₀ N₀ i := by
  fin_cases i
  · exact mul_nonneg hαc hβR
  · exact div_nonneg (mul_nonneg (mul_nonneg hβN (sub_nonneg.mpr hα)) hR₀) hN₀.le
  · exact mul_nonneg hγA hβA

/-- The canonical choice `optimalAllocation b_1 b_2 b_3` satisfies `IsOptimalThreatAllocation`. -/
theorem optimalAllocation_isOptimalThreatAllocation (b₁ b₂ b₃ : ℝ) :
    IsOptimalThreatAllocation b₁ b₂ b₃ (optimalAllocation b₁ b₂ b₃) := by
  rw [optimalAllocation_def, isOptimalThreatAllocation_def]
  split_ifs with h₁ h₂
  · exact Or.inl ⟨rfl, h₁⟩
  · exact Or.inr (Or.inl ⟨rfl, h₂⟩)
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rcases le_total b₁ b₂ with h12 | h21 <;> rcases le_total b₁ b₃ with h13 | h31 <;>
      rcases le_total b₂ b₃ with h23 | h32 <;> grind

/-- Every allocation satisfying `IsOptimalThreatAllocation` is admissible. -/
theorem IsOptimalThreatAllocation.mem_admissibleAllocations {b₁ b₂ b₃ : ℝ} {π : Fin 3 → ℝ}
    (h : IsOptimalThreatAllocation b₁ b₂ b₃ π) :
    π ∈ admissibleAllocations := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact allocR_mem_admissibleAllocations
  · exact allocN_mem_admissibleAllocations
  · exact allocA_mem_admissibleAllocations

/-- The canonical optimal allocation `optimalAllocation b_1 b_2 b_3` is admissible. -/
theorem optimalAllocation_mem_admissibleAllocations (b₁ b₂ b₃ : ℝ) :
    optimalAllocation b₁ b₂ b₃ ∈ admissibleAllocations :=
  (optimalAllocation_isOptimalThreatAllocation b₁ b₂ b₃).mem_admissibleAllocations

/-- Every allocation satisfying `IsOptimalThreatAllocation` has zero product of its first two
coordinates (`\pi_1 \pi_2 = 0`), eliminating the quadratic term in the cumulative-fire ODE. -/
theorem IsOptimalThreatAllocation.prod_zero {b₁ b₂ b₃ : ℝ} {π : Fin 3 → ℝ}
    (h : IsOptimalThreatAllocation b₁ b₂ b₃ π) :
    π 0 * π 1 = 0 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

/-- Every allocation satisfying `IsOptimalThreatAllocation` attains the maximum threatening rate
`\max(b_1, b_2, b_3)` in inner product with `(b_1, b_2, b_3)`. -/
theorem IsOptimalThreatAllocation.threat_dot_eq_max {b₁ b₂ b₃ : ℝ} {π : Fin 3 → ℝ}
    (h : IsOptimalThreatAllocation b₁ b₂ b₃ π) :
    b₁ * π 0 + b₂ * π 1 + b₃ * π 2 = max b₁ (max b₂ b₃) := by
  rcases h with ⟨rfl, h12, h13⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
  · simp only [allocR_zero, allocR_one, allocR_two, mul_one, mul_zero, add_zero]
    exact (max_eq_left (max_le h12 h13)).symm
  · simp only [allocN_zero, allocN_one, allocN_two, mul_one, mul_zero, zero_add, add_zero]
    have h21 : b₁ ≤ b₂ := by grind
    have h23 : b₃ ≤ b₂ := by grind
    rw [max_eq_left h23, max_eq_right h21]
  · simp only [allocA_zero, allocA_one, allocA_two, mul_one, mul_zero, zero_add]
    have h31 : b₁ ≤ b₃ := by grind
    have h32 : b₂ ≤ b₃ := by grind
    rw [max_eq_right h32, max_eq_right h31]

/-- Every allocation satisfying `IsOptimalThreatAllocation` maximizes the threatening-rate inner
product over all admissible allocations. -/
theorem IsOptimalThreatAllocation.threat_dot_ge {b₁ b₂ b₃ : ℝ} {π π' : Fin 3 → ℝ}
    (h : IsOptimalThreatAllocation b₁ b₂ b₃ π) (hπ' : π' ∈ admissibleAllocations) :
    b₁ * π' 0 + b₂ * π' 1 + b₃ * π' 2 ≤ b₁ * π 0 + b₂ * π 1 + b₃ * π 2 := by
  rw [h.threat_dot_eq_max]
  obtain ⟨h01, hsum⟩ := mem_admissibleAllocations_iff.mp hπ'
  set M := max b₁ (max b₂ b₃)
  have hb₁ : b₁ ≤ M := le_max_left _ _
  have hb₂ : b₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hb₃ : b₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsum' : π' 0 + π' 1 + π' 2 = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  calc
    b₁ * π' 0 + b₂ * π' 1 + b₃ * π' 2
      ≤ M * π' 0 + M * π' 1 + M * π' 2 := by
        gcongr
        · exact (h01 0).1
        · exact (h01 1).1
        · exact (h01 2).1
    _ = M * (π' 0 + π' 1 + π' 2) := by ring
    _ = M := by rw [hsum', mul_one]

/-! ### ODE Trajectory Uniqueness and Local Existence -/

theorem isMixedNCWTrajOn_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (T : ℝ) (B R N A : ℝ → ℝ) :
    IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A ↔
      B 0 = B₀ ∧ R 0 = R₀ ∧ N 0 = N₀ ∧ A 0 = A₀ ∧
      ContinuousOn B (Set.Icc 0 T) ∧ ContinuousOn R (Set.Icc 0 T) ∧
      ContinuousOn N (Set.Icc 0 T) ∧ ContinuousOn A (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt B (-attritionFunc αd αc N₀ (N t) * R t - γA * A t) t) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt R (-π 0 * βR * B t) t) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt N (-π 1 * βN * B t) t) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt A (-π 2 * βA * B t) t) :=
  Iff.rfl

theorem isFirstStageTrajOn_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (T : ℝ) (B R N A : ℝ → ℝ) :
    IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A ↔
      IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A ∧
      ∀ t ∈ Set.Icc 0 T, 0 ≤ B t ∧ 0 ≤ R t ∧ 0 ≤ N t ∧ 0 ≤ A t :=
  Iff.rfl

private noncomputable def ncwField (βR βA βN αc αd γA N₀ : ℝ) (π : Fin 3 → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-attritionFunc αd αc N₀ x.2.2.1 * x.2.1 - γA * x.2.2.2,
    -π 0 * βR * x.1,
    -π 1 * βN * x.1,
    -π 2 * βA * x.1)

private lemma contDiffAt_ncwField {βR βA βN αc αd γA N₀ : ℝ} (hN₀ : N₀ ≠ 0)
    (π : Fin 3 → ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    ContDiffAt ℝ 1 (ncwField βR βA βN αc αd γA N₀ π) x := by
  have hB : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ × ℝ ↦ y.1) x := contDiff_fst.contDiffAt
  have hR : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ × ℝ ↦ y.2.1) x :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hN : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ × ℝ ↦ y.2.2.1) x :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hA : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × ℝ × ℝ ↦ y.2.2.2) x :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hf1 : ContDiffAt ℝ 1
      (fun y : ℝ × ℝ × ℝ × ℝ ↦ -attritionFunc αd αc N₀ y.2.2.1 * y.2.1 - γA * y.2.2.2) x := by
    simp only [attritionFunc_def]
    exact (((contDiffAt_const.add
      ((contDiffAt_const.sub contDiffAt_const).mul (hN.div contDiffAt_const hN₀))).neg).mul
      hR).sub (contDiffAt_const.mul hA)
  exact hf1.prodMk
    ((contDiffAt_const.mul hB).prodMk
      ((contDiffAt_const.mul hB).prodMk (contDiffAt_const.mul hB)))

private lemma hasDerivWithinAt_Ici_zero_of_traj
    {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ} {π : Fin 3 → ℝ} {T : ℝ}
    {B R N A : ℝ → ℝ} (hN₀ : N₀ ≠ 0) (hT : 0 < T)
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    HasDerivWithinAt (fun t ↦ (B t, R t, N t, A t))
      (ncwField βR βA βN αc αd γA N₀ π (B 0, R 0, N 0, A 0)) (Set.Ici 0) 0 := by
  rcases htraj with ⟨_, _, _, _, hBc, hRc, hNc, hAc, hBd, hRd, hNd, hAd⟩
  let f : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ (B t, R t, N t, A t)
  let v := ncwField βR βA βN αc αd γA N₀ π
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    hBc.prodMk (hRc.prodMk (hNc.prodMk hAc))
  have hf_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (v (f t)) t := fun t ht ↦
    (hBd t ht).prodMk ((hRd t ht).prodMk ((hNd t ht).prodMk (hAd t ht)))
  have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 T) :=
    fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt
  have hf_lim : ContinuousWithinAt f (Set.Ioo 0 T) 0 :=
    (hf_cont 0 (Set.left_mem_Icc.mpr hT.le)).mono Set.Ioo_subset_Icc_self
  have hs : Set.Ioo 0 T ∈ nhdsWithin 0 (Set.Ioi 0) := Ioo_mem_nhdsGT hT
  have hcont_v : ContinuousAt v (f 0) := (contDiffAt_ncwField hN₀ π (f 0)).continuousAt
  have hf_lim' : Filter.Tendsto (fun x ↦ deriv f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (v (f 0))) := by
    have h1 : Filter.Tendsto (fun x ↦ v (f x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (v (f 0))) := by
      refine hcont_v.tendsto.comp ?_
      exact hf_lim.tendsto.mono_left (nhdsWithin_le_of_mem hs)
    refine h1.congr' ?_
    filter_upwards [hs] with x hx
    exact (hf_deriv x hx).deriv.symm
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hf_diff hf_lim hs hf_lim'

/-- Uniqueness of solutions to the mixed NCW differential equation system on `[0, T]` for `0 \le T`
and `N_0 \ne 0`. -/
theorem isMixedNCWTrajOn_eqOn {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B₁ R₁ N₁ A₁ B₂ R₂ N₂ A₂ : ℝ → ℝ}
    (hN₀ : N₀ ≠ 0) (hT : 0 ≤ T)
    (h₁ : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B₁ R₁ N₁ A₁)
    (h₂ : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B₂ R₂ N₂ A₂) :
    Set.EqOn B₁ B₂ (Set.Icc 0 T) ∧ Set.EqOn R₁ R₂ (Set.Icc 0 T) ∧
      Set.EqOn N₁ N₂ (Set.Icc 0 T) ∧ Set.EqOn A₁ A₂ (Set.Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · intro t ht
        rw [Set.Icc_self, Set.mem_singleton_iff] at ht
        subst ht
        simp [h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1]
  · let f₁ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ (B₁ t, R₁ t, N₁ t, A₁ t)
    let f₂ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ (B₂ t, R₂ t, N₂ t, A₂ t)
    let v := ncwField βR βA βN αc αd γA N₀ π
    have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 T) :=
      h₁.2.2.2.2.1.prodMk (h₁.2.2.2.2.2.1.prodMk (h₁.2.2.2.2.2.2.1.prodMk h₁.2.2.2.2.2.2.2.1))
    have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 T) :=
      h₂.2.2.2.2.1.prodMk (h₂.2.2.2.2.2.1.prodMk (h₂.2.2.2.2.2.2.1.prodMk h₂.2.2.2.2.2.2.2.1))
    have hcomp : IsCompact ((f₁ '' Set.Icc 0 T) ∪ (f₂ '' Set.Icc 0 T)) :=
      (isCompact_Icc.image_of_continuousOn hf₁_cont).union
        (isCompact_Icc.image_of_continuousOn hf₂_cont)
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ × ℝ)
    have hv_cd : ContDiffOn ℝ 1 v (Metric.closedBall 0 M) :=
      fun x _ ↦ (contDiffAt_ncwField hN₀ π x).contDiffWithinAt
    obtain ⟨K, hK⟩ := hv_cd.exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 M) (isCompact_closedBall 0 M)
    have hf₁_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f₁ (v (f₁ t)) (Set.Ici t) t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact hasDerivWithinAt_Ici_zero_of_traj hN₀ hTpos h₁
      · exact ((h₁.2.2.2.2.2.2.2.2.1 t ⟨htpos, ht.2⟩).prodMk
          ((h₁.2.2.2.2.2.2.2.2.2.1 t ⟨htpos, ht.2⟩).prodMk
            ((h₁.2.2.2.2.2.2.2.2.2.2.1 t ⟨htpos, ht.2⟩).prodMk
              (h₁.2.2.2.2.2.2.2.2.2.2.2 t ⟨htpos, ht.2⟩)))).hasDerivWithinAt
    have hf₂_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f₂ (v (f₂ t)) (Set.Ici t) t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact hasDerivWithinAt_Ici_zero_of_traj hN₀ hTpos h₂
      · exact ((h₂.2.2.2.2.2.2.2.2.1 t ⟨htpos, ht.2⟩).prodMk
          ((h₂.2.2.2.2.2.2.2.2.2.1 t ⟨htpos, ht.2⟩).prodMk
            ((h₂.2.2.2.2.2.2.2.2.2.2.1 t ⟨htpos, ht.2⟩).prodMk
              (h₂.2.2.2.2.2.2.2.2.2.2.2 t ⟨htpos, ht.2⟩)))).hasDerivWithinAt
    have heq : Set.EqOn f₁ f₂ (Set.Icc 0 T) :=
      ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK) hf₁_cont hf₁_deriv
        (fun t ht ↦ hM (Or.inl (Set.mem_image_of_mem f₁ (Set.Ico_subset_Icc_self ht))))
        hf₂_cont hf₂_deriv
        (fun t ht ↦ hM (Or.inr (Set.mem_image_of_mem f₂ (Set.Ico_subset_Icc_self ht))))
        (by simp [f₁, f₂, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1,
          h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1])
    refine ⟨fun t ht ↦ congrArg Prod.fst (heq ht),
      fun t ht ↦ congrArg (Prod.fst ∘ Prod.snd) (heq ht),
      fun t ht ↦ congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) (heq ht),
      fun t ht ↦ congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) (heq ht)⟩

/-- Local existence of a solution trajectory to the mixed NCW differential equation system for any
initial condition with `N_0 \ne 0`. -/
theorem exists_local_isMixedNCWTrajOn
    (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) (hN₀ : N₀ ≠ 0) :
    ∃ T > 0, ∃ B R N A : ℝ → ℝ,
      IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A := by
  obtain ⟨α, hα0, ε, hε, hderiv⟩ :=
    (contDiffAt_ncwField hN₀ π
      (B₀, R₀, N₀, A₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hderiv
  refine ⟨ε / 2, half_pos hε, fun t ↦ (α t).1, fun t ↦ (α t).2.1,
    fun t ↦ (α t).2.2.1, fun t ↦ (α t).2.2.2, ?_⟩
  have hsub_icc : Set.Icc 0 (ε / 2) ⊆ Set.Ioo (-ε) ε :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_ioo : Set.Ioo 0 (ε / 2) ⊆ Set.Ioo (-ε) ε :=
    Set.Ioo_subset_Icc_self.trans hsub_icc
  have hcont : ContinuousOn α (Set.Icc 0 (ε / 2)) :=
    fun t ht ↦ (hderiv t (hsub_icc ht)).continuousAt.continuousWithinAt
  let L₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let L₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  let L₃ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  let L₄ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  refine ⟨congrArg Prod.fst hα0, congrArg (Prod.fst ∘ Prod.snd) hα0,
    congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hα0,
    congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hα0,
    continuous_fst.comp_continuousOn hcont,
    (continuous_fst.comp continuous_snd).comp_continuousOn hcont,
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hcont,
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hcont,
    ?_, ?_, ?_, ?_⟩
  · exact fun t ht ↦ L₁.hasFDerivAt.comp_hasDerivAt t (hderiv t (hsub_ioo ht))
  · exact fun t ht ↦ L₂.hasFDerivAt.comp_hasDerivAt t (hderiv t (hsub_ioo ht))
  · exact fun t ht ↦ L₃.hasFDerivAt.comp_hasDerivAt t (hderiv t (hsub_ioo ht))
  · exact fun t ht ↦ L₄.hasFDerivAt.comp_hasDerivAt t (hderiv t (hsub_ioo ht))

/-- Local existence of a nonnegative first-stage trajectory when all initial troop levels are
strictly positive. -/
theorem exists_firstStage_isMixedNCWTrajOn
    (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ)
    (hB₀ : 0 < B₀) (hR₀ : 0 < R₀) (hN₀ : 0 < N₀) (hA₀ : 0 < A₀) :
    ∃ T > 0, ∃ B R N A : ℝ → ℝ,
      IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A := by
  obtain ⟨T₁, hT₁, B, R, N, A, htraj⟩ :=
    exists_local_isMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π hN₀.ne'
  rcases htraj with ⟨hB0, hR0, hN0, hA0, hBc, hRc, hNc, hAc, hBd, hRd, hNd, hAd⟩
  have hmem : ∀ᶠ t in nhdsWithin 0 (Set.Icc 0 T₁),
      0 < B t ∧ 0 < R t ∧ 0 < N t ∧ 0 < A t := by
    refine ((hBc 0 (Set.left_mem_Icc.mpr hT₁.le)).eventually (Ioi_mem_nhds (hB0 ▸ hB₀))).and
      (((hRc 0 (Set.left_mem_Icc.mpr hT₁.le)).eventually (Ioi_mem_nhds (hR0 ▸ hR₀))).and
        (((hNc 0 (Set.left_mem_Icc.mpr hT₁.le)).eventually (Ioi_mem_nhds (hN0 ▸ hN₀))).and
          ((hAc 0 (Set.left_mem_Icc.mpr hT₁.le)).eventually (Ioi_mem_nhds (hA0 ▸ hA₀)))))
  change {t | 0 < B t ∧ 0 < R t ∧ 0 < N t ∧ 0 < A t} ∈ nhdsWithin 0 (Set.Icc 0 T₁) at hmem
  rw [nhdsWithin_Icc_eq_nhdsGE hT₁, mem_nhdsGE_iff_exists_Icc_subset] at hmem
  obtain ⟨δ, hδpos, hδsub⟩ := hmem
  refine ⟨min δ T₁, lt_min hδpos hT₁, B, R, N, A,
    ⟨hB0, hR0, hN0, hA0,
      hBc.mono (Set.Icc_subset_Icc_right (min_le_right _ _)),
      hRc.mono (Set.Icc_subset_Icc_right (min_le_right _ _)),
      hNc.mono (Set.Icc_subset_Icc_right (min_le_right _ _)),
      hAc.mono (Set.Icc_subset_Icc_right (min_le_right _ _)),
      fun t ht ↦ hBd t (Set.Ioo_subset_Ioo_right (min_le_right _ _) ht),
      fun t ht ↦ hRd t (Set.Ioo_subset_Ioo_right (min_le_right _ _) ht),
      fun t ht ↦ hNd t (Set.Ioo_subset_Ioo_right (min_le_right _ _) ht),
      fun t ht ↦ hAd t (Set.Ioo_subset_Ioo_right (min_le_right _ _) ht)⟩, ?_⟩
  intro t ht
  obtain ⟨hBt, hRt, hNt, hAt⟩ := hδsub (Set.Icc_subset_Icc_right (min_le_left _ _) ht)
  exact ⟨hBt.le, hRt.le, hNt.le, hAt.le⟩

/-! ### Closed-Form Pure-Strategy Solutions -/

theorem pureCumFire_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t =
      let c₂ := threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 +
        threatRateA γA βA * π 2
      let c₃ := αc * R₀ + γA * A₀
      if 0 < c₂ then
        let ω := Real.sqrt c₂
        (B₀ / ω) * Real.sinh (ω * t) + (c₃ / c₂) * (1 - Real.cosh (ω * t))
      else if c₂ = 0 then
        B₀ * t - (c₃ / 2) * t ^ 2
      else
        let ω := Real.sqrt (-c₂)
        (B₀ / ω) * Real.sin (ω * t) + (c₃ / c₂) * (1 - Real.cos (ω * t)) :=
  rfl

theorem pureTrajB_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t =
      let c₂ := threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 +
        threatRateA γA βA * π 2
      let c₃ := αc * R₀ + γA * A₀
      if 0 < c₂ then
        let ω := Real.sqrt c₂
        B₀ * Real.cosh (ω * t) - (c₃ / ω) * Real.sinh (ω * t)
      else if c₂ = 0 then
        B₀ - c₃ * t
      else
        let ω := Real.sqrt (-c₂)
        B₀ * Real.cos (ω * t) - (c₃ / ω) * Real.sin (ω * t) :=
  rfl

theorem pureTrajR_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    pureTrajR βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t =
      R₀ - π 0 * βR * pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t :=
  rfl

theorem pureTrajN_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    pureTrajN βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t =
      N₀ - π 1 * βN * pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t :=
  rfl

theorem pureTrajA_def (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    pureTrajA βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t =
      A₀ - π 2 * βA * pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t :=
  rfl

@[simp]
theorem pureCumFire_zero (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) :
    pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π 0 = 0 := by
  rw [pureCumFire_def]
  dsimp only
  split_ifs <;> simp

@[simp]
theorem pureTrajB_zero (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) :
    pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π 0 = B₀ := by
  rw [pureTrajB_def]
  dsimp only
  split_ifs <;> simp

@[simp]
theorem pureTrajR_zero (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) :
    pureTrajR βR βA βN αc αd γA B₀ R₀ N₀ A₀ π 0 = R₀ := by
  simp [pureTrajR_def]

@[simp]
theorem pureTrajN_zero (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) :
    pureTrajN βR βA βN αc αd γA B₀ R₀ N₀ A₀ π 0 = N₀ := by
  simp [pureTrajN_def]

@[simp]
theorem pureTrajA_zero (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) :
    pureTrajA βR βA βN αc αd γA B₀ R₀ N₀ A₀ π 0 = A₀ := by
  simp [pureTrajA_def]

/-- Derivative of `pureCumFire` equals `pureTrajB` at every `t : \mathbb{R}`. -/
theorem hasDerivAt_pureCumFire (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
      (pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t) t := by
  set c₂ := threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 +
    threatRateA γA βA * π 2
  set c₃ := αc * R₀ + γA * A₀
  have hcf : pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π = fun s ↦
      if 0 < c₂ then
        let ω := Real.sqrt c₂
        (B₀ / ω) * Real.sinh (ω * s) + (c₃ / c₂) * (1 - Real.cosh (ω * s))
      else if c₂ = 0 then
        B₀ * s - (c₃ / 2) * s ^ 2
      else
        let ω := Real.sqrt (-c₂)
        (B₀ / ω) * Real.sin (ω * s) + (c₃ / c₂) * (1 - Real.cos (ω * s)) :=
    funext (pureCumFire_def βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
  rw [hcf, pureTrajB_def]
  dsimp only
  split_ifs with hc₂ hc₂0
  · set ω := Real.sqrt c₂
    have hω_ne : ω ≠ 0 := Real.sqrt_ne_zero'.mpr hc₂
    have hω_sq : ω * ω = c₂ := Real.mul_self_sqrt hc₂.le
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 : HasDerivAt (fun s ↦ (B₀ / ω) * Real.sinh (ω * s))
        ((B₀ / ω) * (Real.cosh (ω * t) * ω)) t :=
      (Real.hasDerivAt_sinh (ω * t)).comp t hlin |>.const_mul (B₀ / ω)
    have h2 : HasDerivAt (fun s ↦ (c₃ / c₂) * (1 - Real.cosh (ω * s)))
        ((c₃ / c₂) * (0 - Real.sinh (ω * t) * ω)) t :=
      ((hasDerivAt_const t 1).sub ((Real.hasDerivAt_cosh (ω * t)).comp t hlin)).const_mul (c₃ / c₂)
    convert h1.add h2 using 1
    rw [← hω_sq]
    field_simp
    ring
  · have h1 : HasDerivAt (fun s ↦ B₀ * s) (B₀ * 1) t := (hasDerivAt_id t).const_mul B₀
    have h2 : HasDerivAt (fun s ↦ (c₃ / 2) * s ^ 2) ((c₃ / 2) * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul (c₃ / 2)
    convert h1.sub h2 using 1
    ring
  · have hc₂_neg : c₂ < 0 := lt_of_le_of_ne (not_lt.mp hc₂) hc₂0
    set ω := Real.sqrt (-c₂)
    have hω_ne : ω ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hc₂_neg)
    have hω_sq : ω * ω = -c₂ := Real.mul_self_sqrt (neg_pos.mpr hc₂_neg).le
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 : HasDerivAt (fun s ↦ (B₀ / ω) * Real.sin (ω * s))
        ((B₀ / ω) * (Real.cos (ω * t) * ω)) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin |>.const_mul (B₀ / ω)
    have h2 : HasDerivAt (fun s ↦ (c₃ / c₂) * (1 - Real.cos (ω * s)))
        ((c₃ / c₂) * (0 - -Real.sin (ω * t) * ω)) t :=
      ((hasDerivAt_const t 1).sub ((Real.hasDerivAt_cos (ω * t)).comp t hlin)).const_mul (c₃ / c₂)
    convert h1.add h2 using 1
    have hc₂_eq : c₂ = -(ω * ω) := by linarith
    rw [hc₂_eq]
    field_simp
    ring

/-- Second-order linear ODE identity for `pureTrajB` at every `t : \mathbb{R}`. -/
theorem hasDerivAt_pureTrajB (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ)
    (π : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
      ((threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 +
          threatRateA γA βA * π 2) *
        pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t - (αc * R₀ + γA * A₀)) t := by
  set c₂ := threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 +
    threatRateA γA βA * π 2
  set c₃ := αc * R₀ + γA * A₀
  have hc₂_def : threatRateR αc βR * π 0 + threatRateN αd αc βN R₀ N₀ * π 1 +
      threatRateA γA βA * π 2 = c₂ := rfl
  have hB : pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π = fun s ↦
      if 0 < c₂ then
        let ω := Real.sqrt c₂
        B₀ * Real.cosh (ω * s) - (c₃ / ω) * Real.sinh (ω * s)
      else if c₂ = 0 then
        B₀ - c₃ * s
      else
        let ω := Real.sqrt (-c₂)
        B₀ * Real.cos (ω * s) - (c₃ / ω) * Real.sin (ω * s) :=
    funext (pureTrajB_def βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
  rw [hB, pureCumFire_def]
  dsimp only
  split_ifs with hc₂ hc₂0
  · set ω := Real.sqrt c₂
    have hω_ne : ω ≠ 0 := Real.sqrt_ne_zero'.mpr hc₂
    have hω_sq : ω * ω = c₂ := Real.mul_self_sqrt hc₂.le
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 : HasDerivAt (fun s ↦ B₀ * Real.cosh (ω * s))
        (B₀ * (Real.sinh (ω * t) * ω)) t :=
      (Real.hasDerivAt_cosh (ω * t)).comp t hlin |>.const_mul B₀
    have h2 : HasDerivAt (fun s ↦ (c₃ / ω) * Real.sinh (ω * s))
        ((c₃ / ω) * (Real.cosh (ω * t) * ω)) t :=
      (Real.hasDerivAt_sinh (ω * t)).comp t hlin |>.const_mul (c₃ / ω)
    convert h1.sub h2 using 1
    rw [hc₂_def, ← hω_sq]
    field_simp
    ring
  · have h1 : HasDerivAt (fun _ : ℝ ↦ B₀) 0 t := hasDerivAt_const t B₀
    have h2 : HasDerivAt (fun s ↦ c₃ * s) (c₃ * 1) t := (hasDerivAt_id t).const_mul c₃
    convert h1.sub h2 using 1
    rw [hc₂0]
    ring
  · have hc₂_neg : c₂ < 0 := lt_of_le_of_ne (not_lt.mp hc₂) hc₂0
    set ω := Real.sqrt (-c₂)
    have hω_ne : ω ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hc₂_neg)
    have hω_sq : ω * ω = -c₂ := Real.mul_self_sqrt (neg_pos.mpr hc₂_neg).le
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h1 : HasDerivAt (fun s ↦ B₀ * Real.cos (ω * s))
        (B₀ * (-Real.sin (ω * t) * ω)) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hlin |>.const_mul B₀
    have h2 : HasDerivAt (fun s ↦ (c₃ / ω) * Real.sin (ω * s))
        ((c₃ / ω) * (Real.cos (ω * t) * ω)) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hlin |>.const_mul (c₃ / ω)
    convert h1.sub h2 using 1
    have hc₂_eq : c₂ = -(ω * ω) := by linarith
    rw [hc₂_def, hc₂_eq]
    field_simp
    ring

private lemma hasDerivAt_affine_cumFire {X B : ℝ → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (B t) t) (c k t : ℝ) :
    HasDerivAt (fun s ↦ c - k * X s) (-k * B t) t := by
  convert (hasDerivAt_const t c).fun_sub ((hX t).const_mul k) using 1
  ring

/-- The explicit closed-form functions `(pureTrajB, pureTrajR, pureTrajN, pureTrajA)` satisfy
`IsMixedNCWTrajOn` on `[0, T]` for every `T : \mathbb{R}`, whenever `N_0 \ne 0` and
`\pi_1 \pi_2 = 0`. -/
theorem isMixedNCWTrajOn_pureTraj
    (βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ) (π : Fin 3 → ℝ) (T : ℝ)
    (hN₀ : N₀ ≠ 0) (hπ : π 0 * π 1 = 0) :
    IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T
      (pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
      (pureTrajR βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
      (pureTrajN βR βA βN αc αd γA B₀ R₀ N₀ A₀ π)
      (pureTrajA βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) := by
  let X := pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  let B := pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  let R := pureTrajR βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  let N := pureTrajN βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  let A := pureTrajA βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (B t) t :=
    hasDerivAt_pureCumFire βR βA βN αc αd γA B₀ R₀ N₀ A₀ π
  have hB_deriv : ∀ t : ℝ,
      HasDerivAt B (-attritionFunc αd αc N₀ (N t) * R t - γA * A t) t := by
    intro t
    convert hasDerivAt_pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π t using 1
    dsimp only [R, N, A]
    simp only [attritionFunc_def, threatRateR_def, threatRateN_def, threatRateA_def,
      pureTrajR_def, pureTrajN_def, pureTrajA_def]
    have hdiff :
        -(αd + (αc - αd) * ((N₀ - π 1 * βN * X t) / N₀)) * (R₀ - π 0 * βR * X t) -
          γA * (A₀ - π 2 * βA * X t) -
        ((αc * βR * π 0 + βN * (αc - αd) * R₀ / N₀ * π 1 + γA * βA * π 2) * X t -
          (αc * R₀ + γA * A₀)) =
        -((αc - αd) * βR * βN * (X t) ^ 2 / N₀) * (π 0 * π 1) := by
      field_simp
      ring
    exact sub_eq_zero.mp (by rw [hdiff, hπ, mul_zero])
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (-π 0 * βR * B t) t := fun t ↦ by
    rw [show R = fun s ↦ R₀ - π 0 * βR * X s from funext (pureTrajR_def _ _ _ _ _ _ _ _ _ _ π)]
    simpa only [neg_mul] using hasDerivAt_affine_cumFire hX_deriv R₀ (π 0 * βR) t
  have hN_deriv : ∀ t : ℝ, HasDerivAt N (-π 1 * βN * B t) t := fun t ↦ by
    rw [show N = fun s ↦ N₀ - π 1 * βN * X s from funext (pureTrajN_def _ _ _ _ _ _ _ _ _ _ π)]
    simpa only [neg_mul] using hasDerivAt_affine_cumFire hX_deriv N₀ (π 1 * βN) t
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (-π 2 * βA * B t) t := fun t ↦ by
    rw [show A = fun s ↦ A₀ - π 2 * βA * X s from funext (pureTrajA_def _ _ _ _ _ _ _ _ _ _ π)]
    simpa only [neg_mul] using hasDerivAt_affine_cumFire hX_deriv A₀ (π 2 * βA) t
  refine ⟨pureTrajB_zero _ _ _ _ _ _ _ _ _ _ π, pureTrajR_zero _ _ _ _ _ _ _ _ _ _ π,
    pureTrajN_zero _ _ _ _ _ _ _ _ _ _ π, pureTrajA_zero _ _ _ _ _ _ _ _ _ _ π,
    fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hR_deriv t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hN_deriv t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hA_deriv t).continuousAt.continuousWithinAt,
    fun t _ ↦ hB_deriv t, fun t _ ↦ hR_deriv t, fun t _ ↦ hN_deriv t, fun t _ ↦ hA_deriv t⟩

/-- Uniqueness of first-stage solutions to the mixed NCW differential equation system on `[0, T]`
for `0 \le T` and `N_0 \ne 0`. -/
theorem isFirstStageTrajOn_eqOn {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B₁ R₁ N₁ A₁ B₂ R₂ N₂ A₂ : ℝ → ℝ}
    (hN₀ : N₀ ≠ 0) (hT : 0 ≤ T)
    (h₁ : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B₁ R₁ N₁ A₁)
    (h₂ : IsFirstStageTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B₂ R₂ N₂ A₂) :
    Set.EqOn B₁ B₂ (Set.Icc 0 T) ∧ Set.EqOn R₁ R₂ (Set.Icc 0 T) ∧
      Set.EqOn N₁ N₂ (Set.Icc 0 T) ∧ Set.EqOn A₁ A₂ (Set.Icc 0 T) :=
  isMixedNCWTrajOn_eqOn hN₀ hT h₁.1 h₂.1

/-- Any solution trajectory on `[0, T]` (`0 \le T`, `N_0 \ne 0`) for an allocation `\pi` with
`\pi_1 \pi_2 = 0` coincides on `[0, T]` with the closed-form pure-strategy trajectory. -/
theorem eqOn_pureTraj_of_isMixedNCWTrajOn {βR βA βN αc αd γA B₀ R₀ N₀ A₀ : ℝ}
    {π : Fin 3 → ℝ} {T : ℝ} {B R N A : ℝ → ℝ}
    (hN₀ : N₀ ≠ 0) (hT : 0 ≤ T) (hπ : π 0 * π 1 = 0)
    (htraj : IsMixedNCWTrajOn βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T B R N A) :
    Set.EqOn B (pureTrajB βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) (Set.Icc 0 T) ∧
    Set.EqOn R (pureTrajR βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) (Set.Icc 0 T) ∧
    Set.EqOn N (pureTrajN βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) (Set.Icc 0 T) ∧
    Set.EqOn A (pureTrajA βR βA βN αc αd γA B₀ R₀ N₀ A₀ π) (Set.Icc 0 T) :=
  isMixedNCWTrajOn_eqOn hN₀ hT htraj
    (isMixedNCWTrajOn_pureTraj βR βA βN αc αd γA B₀ R₀ N₀ A₀ π T hN₀ hπ)

end Papers.arxiv_2104_02983
end
