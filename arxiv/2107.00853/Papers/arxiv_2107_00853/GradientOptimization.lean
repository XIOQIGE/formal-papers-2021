module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evgeny Bobrov, Boris Chinyaev, Viktor Kuznetsov, Hao Lu, Dmitrii Minenkov, Sergey Troshin, Daniil
Yudakov, and Danila Zaev, "Adaptive Regularized Zero-Forcing Beamforming in Massive MIMO with
Multi-Antenna Users", arXiv:2107.00853 (v6), https://arxiv.org/abs/2107.00853. Original paper
copyright (c) 2021-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_00853.ObjectiveSmoothness

/-!
# Gradient-Based Optimal Regularization Algorithm

Formalization of Algorithm 1: ARZF-matched initialization `optInitReg`,
Riesz steepest-ascent direction `steepestAscentDir`, positive-orthant exact line search
`posLineSearchStep` (with non-strict ascent and strict local ascent along nonzero Fréchet
gradients and L-BFGS directions), recursive `N`-step iteration `optIterate`, genuine
history-dependent L-BFGS two-loop recursion (`lbfgsInitScale`, `lbfgsTwoLoopWithGamma`,
`lbfgsDirection`, `lbfgsUpdateHistory`, `optLBFGSIterate`, `optLBFGSPrecoder`) with gradient and
step-change stopping criteria, transmit power feasibility, zero-step ARZF coincidence, and
unconditional positive-orthant preservation and monotonic objective ascent under per-user reduced
SVD, following Section 2.3.3 (lines 781–858) of Bobrov, Chinyaev, Kuznetsov, Lu, Minenkov,
Troshin, Yudakov, and Zaev (`arXiv:2107.00853v6`).

## Main declarations

- **Initialization and search directions**:
  `Papers.arxiv_2107_00853.optInitReg` (`_def`, `_apply`, `_pos`),
  `Papers.arxiv_2107_00853.steepestAscentDir` (`_def`, `_apply`).
- **Positive-orthant exact line search**:
  `Papers.arxiv_2107_00853.maxPosStep` (`_def`, `_apply`),
  `Papers.arxiv_2107_00853.posLineSearchStep` (`_def`, `_apply`, `_ascent`,
  `_strict_ascent_of_dot_pos`, `_strict_ascent`).
- **Algorithm 1 iteration and precoder**:
  `Papers.arxiv_2107_00853.optIterate` (`_zero`, `_succ`),
  `Papers.arxiv_2107_00853.optPrecoder` (`_def`, `_apply`, `_hasPerAntennaPower`,
  `_hasTotalPower`, `_zero_steps`),
  `Papers.arxiv_2107_00853.optIterate_monotone_steps`,
  `Papers.arxiv_2107_00853.optIterate_posLineSearchStep_monotone_steps`,
  `Papers.arxiv_2107_00853.optObjective_monotone_steps`,
  `Papers.arxiv_2107_00853.optIterate_pos_and_monotone`,
  `Papers.arxiv_2107_00853.optIterate_pos_and_monotone_of_isUserReducedSVD`.
- **History-dependent L-BFGS two-loop Algorithm 1**:
  `Papers.arxiv_2107_00853.lbfgsInitScale`,
  `Papers.arxiv_2107_00853.lbfgsTwoLoopWithGamma` (`_dot_pos`),
  `Papers.arxiv_2107_00853.lbfgsDirection` (`_nil`, `_dot_pos`),
  `Papers.arxiv_2107_00853.lbfgsUpdateHistory`,
  `Papers.arxiv_2107_00853.posLineSearchStep_lbfgs_strict_ascent`,
  `Papers.arxiv_2107_00853.optLBFGSIterateAux` (`_zero`, `_succ`),
  `Papers.arxiv_2107_00853.optLBFGSIterate` (`_zero`, `_monotone_steps`,
  `_posLineSearchStep_monotone_steps`, `_pos_and_monotone_of_isUserReducedSVD`),
  `Papers.arxiv_2107_00853.optLBFGSPrecoder` (`_def`, `_apply`, `_hasPerAntennaPower`,
  `_hasTotalPower`, `_zero_steps`).

## Source correspondence

Corresponds to `interacttfssample_cond.tex`
(`arXiv:2107.00853v6`), Section 2.3.3:
- Iterative OPT algorithm (Algorithm 1, lines 783–817 & 850–855):
  `optInitReg`, `steepestAscentDir`, `maxPosStep`, `posLineSearchStep`, `optIterate`,
  `optPrecoder`, `lbfgsTwoLoopWithGamma`, `lbfgsDirection`, `optLBFGSIterate`,
  `optLBFGSPrecoder`, and their ascent and feasibility theorems.

## Formalization notes

Both the general direction-map scheme (`optIterate`, `optPrecoder`) and the explicit
history-dependent limited-memory BFGS (L-BFGS) two-loop recursion (`lbfgsDirection`,
`optLBFGSIterate`, `optLBFGSPrecoder`) are formalized. In `optLBFGSIterate`, curvature pairs
`(r_{n+1} - r_n, g_n - g_{n+1})` for maximizing `J^{SE}` (minimizing `-J^{SE}`) are appended to a
bounded window of size `mem` whenever `0 < (r_{n+1} - r_n) ⬝ᵥ (g_n - g_{n+1})`, guaranteeing
strictly positive-definite search directions and unconditional monotonic ascent.
-/

public section

namespace Papers.arxiv_2107_00853

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Gradient-Based Optimal Regularization Algorithm -/

section Algorithm1

/-- Initial regularization vector `r₀ l = (L σ² / P) * (s l ^ 2)⁻¹` for Algorithm 1. -/
@[expose]
noncomputable def optInitReg {ιL : Type*} (s : ιL → ℝ) (L : ℕ) (σ P : ℝ) : ιL → ℝ :=
  fun l ↦ ((L : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹

/-- Definitional equality for `optInitReg`. -/
theorem optInitReg_def {ιL : Type*} (s : ιL → ℝ) (L : ℕ) (σ P : ℝ) :
    optInitReg s L σ P = fun l ↦ ((L : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹ := rfl

/-- Coordinate evaluation of `optInitReg`. -/
@[simp, grind =]
theorem optInitReg_apply {ιL : Type*} (s : ιL → ℝ) (L : ℕ) (σ P : ℝ) (l : ιL) :
    optInitReg s L σ P l = ((L : ℝ) * σ ^ 2 / P) * (s l ^ 2)⁻¹ := rfl

/-- Initial regularization parameters `optInitReg s L σ P` are strictly positive whenever
`0 < L`, `σ ≠ 0`, `0 < P`, and all singular values `s l` are nonzero. -/
theorem optInitReg_pos {ιL : Type*} (s : ιL → ℝ) {L : ℕ} (hL : 0 < L)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P) (hs : ∀ l, s l ≠ 0) (l : ιL) :
    0 < optInitReg s L σ P l := by
  rw [optInitReg_apply]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hs_pos : 0 < s l ^ 2 := sq_pos_of_ne_zero (hs l)
  positivity

/-- Steepest-ascent direction operator `g ↦ (fun l ↦ g (Pi.single l 1))` mapping a continuous
linear functional `g : (ιL → ℝ) →L[ℝ] ℝ` to its Riesz gradient vector in `ℝ^{ιL}`. -/
@[expose]
noncomputable def steepestAscentDir {ιL : Type*} [DecidableEq ιL]
    (g : (ιL → ℝ) →L[ℝ] ℝ) : ιL → ℝ := fun l ↦ g (Pi.single l 1)

/-- Definitional equality for `steepestAscentDir`. -/
theorem steepestAscentDir_def {ιL : Type*} [DecidableEq ιL] (g : (ιL → ℝ) →L[ℝ] ℝ) :
    steepestAscentDir g = fun l ↦ g (Pi.single l 1) := rfl

/-- Coordinate evaluation of `steepestAscentDir`. -/
@[simp, grind =]
theorem steepestAscentDir_apply {ιL : Type*} [DecidableEq ιL]
    (g : (ιL → ℝ) →L[ℝ] ℝ) (l : ιL) : steepestAscentDir g l = g (Pi.single l 1) := rfl

/-- Maximum step length in `[0, B]` keeping `r + t • d` strictly positive in every coordinate. -/
@[expose]
noncomputable def maxPosStep {ιL : Type*} [Fintype ιL] (r d : ιL → ℝ) (B : ℝ) : ℝ :=
  if h : (Finset.univ : Finset ιL).Nonempty then
    min B (Finset.univ.inf' h fun l ↦ if d l < 0 then r l / (2 * (-d l)) else B)
  else B

/-- Definitional equality for `maxPosStep`. -/
theorem maxPosStep_def {ιL : Type*} [Fintype ιL] (r d : ιL → ℝ) (B : ℝ) : maxPosStep r d B =
    if h : (Finset.univ : Finset ιL).Nonempty then
      min B (Finset.univ.inf' h fun l ↦ if d l < 0 then r l / (2 * (-d l)) else B)
    else B := rfl

/-- Evaluation of `maxPosStep` when `ιL` is nonempty. -/
@[simp, grind =]
theorem maxPosStep_apply {ιL : Type*} [Fintype ιL] [Nonempty ιL] (r d : ιL → ℝ) (B : ℝ) :
    maxPosStep r d B = min B (Finset.univ.inf' Finset.univ_nonempty
      fun l ↦ if d l < 0 then r l / (2 * (-d l)) else B) := by
  simp only [maxPosStep_def, Finset.univ_nonempty, ↓reduceDIte]

private lemma maxPosStep_nonneg {ιL : Type*} [Fintype ιL]
    (r d : ιL → ℝ) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ l, 0 ≤ r l) : 0 ≤ maxPosStep r d B := by
  rw [maxPosStep_def]
  split_ifs with h
  · refine le_min hB (Finset.le_inf' _ _ fun l _ ↦ ?_)
    split_ifs with hdl
    · have hneg : 0 ≤ -d l := neg_nonneg.mpr hdl.le; have hrl : 0 ≤ r l := hr l; positivity
    · exact hB
  · exact hB

private lemma maxPosStep_pos {ιL : Type*} [Fintype ιL]
    (r d : ιL → ℝ) {B : ℝ} (hB : 0 < B) (hr : ∀ l, 0 < r l) : 0 < maxPosStep r d B := by
  rw [maxPosStep_def]
  split_ifs with h
  · rw [lt_min_iff]
    refine ⟨hB, (Finset.lt_inf'_iff _).mpr fun l _ ↦ ?_⟩
    split_ifs with hdl
    · have hneg : 0 < -d l := neg_pos.mpr hdl; have hrl : 0 < r l := hr l; positivity
    · exact hB
  · exact hB

private lemma add_smul_pos_of_mem_Icc {ιL : Type*} [Fintype ιL] (r d : ιL → ℝ) (B : ℝ)
    (hr : ∀ l, 0 < r l) {t : ℝ} (ht : t ∈ Set.Icc 0 (maxPosStep r d B)) (l : ιL) :
    0 < (r + t • d) l := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrl : 0 < r l := hr l
  by_cases hdl : d l < 0
  · have hneg : 0 < -d l := neg_pos.mpr hdl
    have hUniv : (Finset.univ : Finset ιL).Nonempty := ⟨l, Finset.mem_univ l⟩
    have hMax : maxPosStep r d B ≤ r l / (2 * (-d l)) := by
      simp only [maxPosStep_def, hUniv, ↓reduceDIte]
      have h1 : min B (Finset.univ.inf' hUniv
          fun l' ↦ if d l' < 0 then r l' / (2 * (-d l')) else B) ≤
          Finset.univ.inf' hUniv
            fun l' ↦ if d l' < 0 then r l' / (2 * (-d l')) else B := min_le_right _ _
      have h2 := Finset.inf'_le
        (fun l' ↦ if d l' < 0 then r l' / (2 * (-d l')) else B) (Finset.mem_univ l)
      simpa [hdl] using h1.trans h2
    have hle : t ≤ r l / (2 * (-d l)) := ht.2.trans hMax
    have hmul : t * (-d l) ≤ r l / 2 := by rw [le_div_iff₀ (by positivity)] at hle; linarith
    linarith
  · push Not at hdl
    linarith [mul_nonneg ht.1 hdl]

/-- Positive-orthant exact line-search step size
`α = arg max_{t ∈ [0, maxPosStep r d B]} J(r + t • d)`. -/
@[expose]
noncomputable def posLineSearchStep {ιL : Type*} [Fintype ιL]
    (J : (ιL → ℝ) → ℝ) (B : ℝ) (r d : ιL → ℝ) : ℝ :=
  Classical.epsilon fun α : ℝ ↦ α ∈ Set.Icc 0 (maxPosStep r d B) ∧
    IsMaxOn (fun t : ℝ ↦ J (r + t • d)) (Set.Icc 0 (maxPosStep r d B)) α

/-- Definitional equality for `posLineSearchStep`. -/
theorem posLineSearchStep_def {ιL : Type*} [Fintype ιL]
    (J : (ιL → ℝ) → ℝ) (B : ℝ) (r d : ιL → ℝ) : posLineSearchStep J B r d =
      Classical.epsilon fun α : ℝ ↦ α ∈ Set.Icc 0 (maxPosStep r d B) ∧
        IsMaxOn (fun t : ℝ ↦ J (r + t • d)) (Set.Icc 0 (maxPosStep r d B)) α := rfl

/-- Evaluation of `posLineSearchStep`. -/
@[simp, grind =]
theorem posLineSearchStep_apply {ιL : Type*} [Fintype ιL]
    (J : (ιL → ℝ) → ℝ) (B : ℝ) (r d : ιL → ℝ) : posLineSearchStep J B r d =
      Classical.epsilon fun α : ℝ ↦ α ∈ Set.Icc 0 (maxPosStep r d B) ∧
        IsMaxOn (fun t : ℝ ↦ J (r + t • d)) (Set.Icc 0 (maxPosStep r d B)) α := rfl

private lemma posLineSearchStep_spec {ιL : Type*} [Fintype ιL]
    (J : (ιL → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B) {r : ιL → ℝ} (hr : ∀ l, 0 < r l)
    (d : ιL → ℝ) (hJ : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l}) :
    posLineSearchStep J B r d ∈ Set.Icc 0 (maxPosStep r d B) ∧
      IsMaxOn (fun t : ℝ ↦ J (r + t • d)) (Set.Icc 0 (maxPosStep r d B))
        (posLineSearchStep J B r d) := by
  have hNonneg : 0 ≤ maxPosStep r d B := maxPosStep_nonneg r d hB fun l ↦ (hr l).le
  have hMaps : Set.MapsTo (fun t : ℝ ↦ r + t • d) (Set.Icc 0 (maxPosStep r d B))
      {x : ιL → ℝ | ∀ l, 0 < x l} := fun t ht ↦ add_smul_pos_of_mem_Icc r d B hr ht
  have hCont : ContinuousOn (fun t : ℝ ↦ J (r + t • d)) (Set.Icc 0 (maxPosStep r d B)) :=
    hJ.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hMaps
  obtain ⟨α, hα_mem, hα_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hNonneg) hCont
  exact Classical.epsilon_spec (p := fun α : ℝ ↦ α ∈ Set.Icc 0 (maxPosStep r d B) ∧
    IsMaxOn (fun t : ℝ ↦ J (r + t • d)) (Set.Icc 0 (maxPosStep r d B)) α) ⟨α, hα_mem, hα_max⟩

/-- Line-search ascent and positivity preservation for `posLineSearchStep` when `J` is continuous
on `{x | ∀ l, 0 < x l}`: the updated point `r + α • d` remains strictly positive and satisfies
`J r ≤ J (r + α • d)`. -/
theorem posLineSearchStep_ascent {ιL : Type*} [Fintype ιL]
    (J : (ιL → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B) {r : ιL → ℝ} (hr : ∀ l, 0 < r l)
    (d : ιL → ℝ) (hJ : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l}) :
    (∀ l, 0 < (r + posLineSearchStep J B r d • d) l) ∧
      J r ≤ J (r + posLineSearchStep J B r d • d) := by
  obtain ⟨hMem, hMax⟩ := posLineSearchStep_spec J hB hr d hJ
  refine ⟨add_smul_pos_of_mem_Icc r d B hr hMem, ?_⟩
  simpa using hMax ⟨le_rfl, maxPosStep_nonneg r d hB fun l ↦ (hr l).le⟩

private lemma fderiv_apply_eq_dotProduct {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (g : (ιL → ℝ) →L[ℝ] ℝ) (d : ιL → ℝ) :
    g d = steepestAscentDir g ⬝ᵥ d := by
  have hd_sum : d = ∑ l : ιL, d l • Pi.single l (1 : ℝ) := by ext l'; simp [Pi.single_apply]
  conv_lhs => rw [hd_sum]
  simp only [map_sum, map_smul, smul_eq_mul, steepestAscentDir_apply, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private lemma steepestAscentDir_ne_zero {ιL : Type*} [Finite ιL] [DecidableEq ιL]
    {g : (ιL → ℝ) →L[ℝ] ℝ} (hg : g ≠ 0) : steepestAscentDir g ≠ 0 := by
  have := Fintype.ofFinite ιL
  intro h0
  apply hg
  ext v
  rw [fderiv_apply_eq_dotProduct, h0, zero_dotProduct, zero_apply]

/-- Strict line-search improvement along any ascent direction `d` satisfying
`0 < steepestAscentDir (fderiv ℝ J r) ⬝ᵥ d` whenever `0 < B`, `∀ l, 0 < r l`, `J` is
differentiable at `r`, and `J` is continuous on `{x | ∀ l, 0 < x l}`. -/
theorem posLineSearchStep_strict_ascent_of_dot_pos {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) {B : ℝ} (hB : 0 < B) {r : ιL → ℝ} (hr : ∀ l, 0 < r l)
    (d : ιL → ℝ) (hJ_cont : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l})
    (hJ_diff : DifferentiableAt ℝ J r)
    (hDot : 0 < steepestAscentDir (fderiv ℝ J r) ⬝ᵥ d) :
    J r < J (r + posLineSearchStep J B r d • d) := by
  have hDeriv_pos : 0 < fderiv ℝ J r d := by
    rw [fderiv_apply_eq_dotProduct]; exact hDot
  let φ : ℝ → ℝ := fun t ↦ J (r + t • d)
  have hLine : HasDerivAt (fun t : ℝ ↦ r + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add r
  have hZero : r + (0 : ℝ) • d = r := by rw [zero_smul, add_zero]
  have hFDeriv : HasFDerivAt J (fderiv ℝ J r) (r + (0 : ℝ) • d) := by
    rw [hZero]; exact hJ_diff.hasFDerivAt
  have hφ : HasDerivAt φ (fderiv ℝ J r d) 0 := hFDeriv.comp_hasDerivAt 0 hLine
  have hSlope : Filter.Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ J r d)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hφ.tendsto_slope_zero_right
  obtain ⟨t, ht_pos, ht_Ioo⟩ := ((hSlope.eventually (eventually_gt_nhds hDeriv_pos)).and
    (Ioo_mem_nhdsGT (maxPosStep_pos r d hB hr))).exists
  have hφ_lt : φ 0 < φ t := by
    rw [div_pos_iff] at ht_pos
    rcases ht_pos with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · exact absurd ht_Ioo.1 h2.not_gt
  obtain ⟨_, hMax⟩ := posLineSearchStep_spec J hB.le hr d hJ_cont
  have hφ0 : φ 0 = J r := by simp [φ]
  exact hφ0 ▸ hφ_lt.trans_le (hMax ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩)

/-- Strict line-search improvement along `steepestAscentDir (fderiv ℝ J r)` whenever `0 < B`,
`∀ l, 0 < r l`, `J` is differentiable at `r`, `fderiv ℝ J r ≠ 0`, and `J` is continuous on
`{x | ∀ l, 0 < x l}`. -/
theorem posLineSearchStep_strict_ascent {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) {B : ℝ} (hB : 0 < B) {r : ιL → ℝ} (hr : ∀ l, 0 < r l)
    (hJ_cont : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l})
    (hJ_diff : DifferentiableAt ℝ J r) (hGrad : fderiv ℝ J r ≠ 0) :
    J r < J (r + posLineSearchStep J B r (steepestAscentDir (fderiv ℝ J r)) •
      steepestAscentDir (fderiv ℝ J r)) := by
  refine posLineSearchStep_strict_ascent_of_dot_pos J hB hr _ hJ_cont hJ_diff ?_
  set g := steepestAscentDir (fderiv ℝ J r)
  have hg_ne : g ≠ 0 := steepestAscentDir_ne_zero hGrad
  have hsq : ∀ l : ιL, 0 ≤ g l * g l := fun l ↦ mul_self_nonneg (g l)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hsq l) fun h0 ↦ hg_ne ?_
  ext l
  have hl : g l * g l = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hsq i).mp h0.symm l (Finset.mem_univ l)
  exact mul_self_eq_zero.mp hl

/-- Recursive `N`-step iterate of Algorithm 1 on objective `J`, using
search direction map `dir` applied to `fderiv ℝ J r`, line-search step size `step r d`, and
early stopping on `‖fderiv ℝ J r‖ ≤ tol.gradTol` or
`|J r_next - J r| ≤ tol.changeTol ∧ ‖r_next - r‖ ≤ tol.changeTol`. -/
@[expose]
noncomputable def optIterate {ιL : Type*} [Fintype ιL]
    (J : (ιL → ℝ) → ℝ)
    (dir : ((ιL → ℝ) →L[ℝ] ℝ) → (ιL → ℝ))
    (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) : ℕ → (ιL → ℝ) → (ιL → ℝ)
  | 0, r => r
  | n + 1, r =>
    let g := fderiv ℝ J r
    if ‖g‖ ≤ tol.gradTol then r
    else
      let d := dir g
      let α := step r d
      let rNext := r + α • d
      if |J rNext - J r| ≤ tol.changeTol ∧ ‖rNext - r‖ ≤ tol.changeTol then rNext
      else optIterate J dir step tol n rNext

/-- Base case (`N = 0`) of `optIterate`. -/
@[simp, grind =]
theorem optIterate_zero {ιL : Type*} [Fintype ιL] (J : (ιL → ℝ) → ℝ)
    (dir : ((ιL → ℝ) →L[ℝ] ℝ) → (ιL → ℝ)) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (r : ιL → ℝ) : optIterate J dir step tol 0 r = r := rfl

/-- Recursive step (`N = n + 1`) of `optIterate`. -/
theorem optIterate_succ {ιL : Type*} [Fintype ιL] (J : (ιL → ℝ) → ℝ)
    (dir : ((ιL → ℝ) →L[ℝ] ℝ) → (ιL → ℝ)) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (n : ℕ) (r : ιL → ℝ) :
    optIterate J dir step tol (n + 1) r =
      let g := fderiv ℝ J r
      if ‖g‖ ≤ tol.gradTol then r
      else
        let d := dir g
        let α := step r d
        let rNext := r + α • d
        if |J rNext - J r| ≤ tol.changeTol ∧ ‖rNext - r‖ ≤ tol.changeTol then rNext
        else optIterate J dir step tol n rNext := rfl

/-- Optimal regularized precoder `W_{OPT}` produced by `N` steps of Algorithm 1 initialized at
`optInitReg s (totalAntennas L) σ P`. -/
@[expose]
noncomputable def optPrecoder {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (N : ℕ) (σ P : ℝ) : Matrix (Fin T) (Σ k, Fin (L k)) ℂ :=
  paramRZF V
    (optIterate (optObjective V H σ P) dir step tol N (optInitReg s (totalAntennas L) σ P)) P

/-- Definitional equality for `optPrecoder`. -/
theorem optPrecoder_def {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (N : ℕ) (σ P : ℝ) :
    optPrecoder H V s dir step tol N σ P = paramRZF V
      (optIterate (optObjective V H σ P) dir step tol N (optInitReg s (totalAntennas L) σ P)) P :=
  rfl

/-- Entrywise evaluation of `optPrecoder`. -/
@[simp, grind =]
theorem optPrecoder_apply {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (N : ℕ) (σ P : ℝ) (t : Fin T) (kl : Σ k, Fin (L k)) :
    optPrecoder H V s dir step tol N σ P t kl = paramRZF V
      (optIterate (optObjective V H σ P) dir step tol N (optInitReg s (totalAntennas L) σ P))
      P t kl := rfl

/-- Algorithm 1 (`optPrecoder`) satisfies the per-antenna transmit power constraint
`HasPerAntennaPower` for every iteration count `N` whenever `0 ≤ P`. -/
theorem optPrecoder_hasPerAntennaPower {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (optPrecoder H V s dir step tol N σ P) P :=
  hasPerAntennaPower_paramRZF V
    (optIterate (optObjective V H σ P) dir step tol N (optInitReg s (totalAntennas L) σ P)) hP

/-- Algorithm 1 (`optPrecoder`) satisfies the total transmit power constraint `HasTotalPower` for
every iteration count `N` whenever `0 ≤ P`. -/
theorem optPrecoder_hasTotalPower {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (optPrecoder H V s dir step tol N σ P) P :=
  hasTotalPower_paramRZF V
    (optIterate (optObjective V H σ P) dir step tol N (optInitReg s (totalAntennas L) σ P)) hP

/-- At `N = 0` iterations, `optPrecoder` coincides with `arzfPerAntennaPrecoder` at the
baseline ARZF regularization `arzfBaselineRegParam (totalAntennas L) σ P`. -/
theorem optPrecoder_zero_steps {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (σ P : ℝ) :
    optPrecoder H V s dir step tol 0 σ P =
      arzfPerAntennaPrecoder V s (arzfBaselineRegParam (totalAntennas L) σ P) P := by
  rw [optPrecoder_def, optIterate_zero (tol := tol), optInitReg_def, ← card_sigma_fin L]
  exact paramRZF_init_eq_arzfPerAntennaPrecoder V s σ P

private lemma optIterate_inv_and_le {ιL : Type*} [Fintype ιL] (J : (ιL → ℝ) → ℝ)
    (dir : ((ιL → ℝ) →L[ℝ] ℝ) → (ιL → ℝ)) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (Inv : (ιL → ℝ) → Prop)
    (hStep : ∀ r, Inv r → ∀ d, Inv (r + step r d • d) ∧ J r ≤ J (r + step r d • d)) :
    ∀ (N : ℕ) (r : ιL → ℝ), Inv r →
      Inv (optIterate J dir step tol N r) ∧ J r ≤ J (optIterate J dir step tol N r)
  | 0, r, hr => ⟨hr, le_rfl⟩
  | n + 1, r, hr => by
    rw [optIterate_succ]
    dsimp only
    split_ifs with hg hc
    · exact ⟨hr, le_rfl⟩
    · exact hStep r hr (dir (fderiv ℝ J r))
    · obtain ⟨hInv1, hLe1⟩ := hStep r hr (dir (fderiv ℝ J r))
      obtain ⟨hInv2, hLe2⟩ := optIterate_inv_and_le J dir step tol Inv hStep n _ hInv1
      exact ⟨hInv2, hLe1.trans hLe2⟩

/-- Step-wise monotonicity of `optIterate`: for `m ≤ N` and an invariant `Inv` preserved with
non-decreasing objective by `step`, `J (optIterate J dir step tol m r) ≤
J (optIterate J dir step tol N r)` whenever `Inv r`. -/
theorem optIterate_monotone_steps {ιL : Type*} [Fintype ιL] (J : (ιL → ℝ) → ℝ)
    (dir : ((ιL → ℝ) →L[ℝ] ℝ) → (ιL → ℝ)) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (Inv : (ιL → ℝ) → Prop)
    (hStep : ∀ r, Inv r → ∀ d, Inv (r + step r d • d) ∧ J r ≤ J (r + step r d • d)) :
    ∀ {m N : ℕ}, m ≤ N → ∀ r : ιL → ℝ, Inv r →
      J (optIterate J dir step tol m r) ≤ J (optIterate J dir step tol N r) := by
  intro m
  induction m with
  | zero =>
      intro N _ r hr
      exact (optIterate_inv_and_le J dir step tol Inv hStep N r hr).2
  | succ m ih =>
      intro N hmn r hr
      cases N with
      | zero => exact absurd hmn (Nat.not_succ_le_zero m)
      | succ n =>
          rw [optIterate_succ, optIterate_succ]
          dsimp only
          split_ifs with hg hc
          · exact le_rfl
          · exact le_rfl
          · exact ih (Nat.le_of_succ_le_succ hmn) _ (hStep r hr _).1

/-- Step-wise monotonicity of `optIterate` using `posLineSearchStep` on the positive orthant
`{x | ∀ l, 0 < x l}`: when `0 ≤ B`, `J` is continuous on `{x | ∀ l, 0 < x l}`, `m ≤ N`, and
`∀ l, 0 < r l`, `J (optIterate ... m r) ≤ J (optIterate ... N r)`. -/
theorem optIterate_posLineSearchStep_monotone_steps {ιL : Type*} [Fintype ιL] (J : (ιL → ℝ) → ℝ)
    (dir : ((ιL → ℝ) →L[ℝ] ℝ) → (ιL → ℝ)) (tol : OptTolerances) {B : ℝ} (hB : 0 ≤ B)
    (hJ : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l}) {m N : ℕ} (hmn : m ≤ N)
    {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    J (optIterate J dir (posLineSearchStep J B) tol m r) ≤
      J (optIterate J dir (posLineSearchStep J B) tol N r) :=
  optIterate_monotone_steps J dir (posLineSearchStep J B) tol (fun x ↦ ∀ l, 0 < x l)
    (fun _ hx d ↦ posLineSearchStep_ascent J hB hx d hJ) hmn r hr

/-- Step-wise monotonic sum-SE ascent of Algorithm 1 along
`posLineSearchStep`: directly from per-user reduced SVD `IsUserReducedSVD`, nonzero active
singular values, `0 < totalAntennas L`, `σ ≠ 0`, `0 < P`, and `0 ≤ B`, the objective is
non-decreasing in the iteration count `m ≤ N`. -/
theorem optObjective_monotone_steps {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (tol : OptTolerances) {m N : ℕ} (hmn : m ≤ N) {σ P B : ℝ}
    (hL : 0 < totalAntennas L) (hσ : σ ≠ 0) (hP : 0 < P) (hB : 0 ≤ B)
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0) :
    let V₀ := truncRightSing V hLR
    let s₀ : (Σ k, Fin (L k)) → ℝ := fun kl ↦ truncSingVals s hLR kl.1 kl.2
    let J := optObjective V₀ H σ P
    let r₀ := optInitReg s₀ (totalAntennas L) σ P
    J (optIterate J dir (posLineSearchStep J B) tol m r₀) ≤
      J (optIterate J dir (posLineSearchStep J B) tol N r₀) := by
  have hCont := continuousOn_optObjective_of_isUserReducedSVD hLR hSVD hL hs hσ hP
  have hPos := optInitReg_pos (fun kl : Σ k, Fin (L k) ↦ truncSingVals s hLR kl.1 kl.2)
    hL hσ hP (fun kl ↦ hs kl.1 kl.2)
  exact optIterate_posLineSearchStep_monotone_steps (optObjective (truncRightSing V hLR) H σ P)
    dir tol hB hCont hmn hPos

/-- Positive-orthant invariance and monotonic improvement of `optObjective` using
`posLineSearchStep` when `optObjective V H σ P` is continuous on `{r | ∀ kl, 0 < r kl}`. -/
theorem optIterate_pos_and_monotone {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (tol : OptTolerances) (N : ℕ) {σ P B : ℝ}
    (hL : 0 < totalAntennas L) (hσ : σ ≠ 0) (hP : 0 < P) (hB : 0 ≤ B)
    (hs : ∀ kl, s kl ≠ 0) (hV : V ≠ 0)
    (hSig : ∀ r, (∀ kl, 0 < r kl) →
      ∀ k (l : Fin (L k)), H k *ᵥ (fun t ↦ paramRZF V r P t ⟨k, l⟩) ≠ 0) :
    (∀ kl, 0 < optIterate (optObjective V H σ P) dir
      (posLineSearchStep (optObjective V H σ P) B) tol N
      (optInitReg s (totalAntennas L) σ P) kl) ∧
      optObjective V H σ P (optInitReg s (totalAntennas L) σ P) ≤
        optObjective V H σ P
          (optIterate (optObjective V H σ P) dir
            (posLineSearchStep (optObjective V H σ P) B) tol N
            (optInitReg s (totalAntennas L) σ P)) := by
  have hCont := continuousOn_optObjective V H σ P hV hσ hSig
  exact optIterate_inv_and_le (optObjective V H σ P) dir
    (posLineSearchStep (optObjective V H σ P) B) tol (fun r ↦ ∀ kl, 0 < r kl)
    (fun r hr d ↦ posLineSearchStep_ascent (optObjective V H σ P) hB hr d hCont)
    N (optInitReg s (totalAntennas L) σ P) (optInitReg_pos s hL hσ hP hs)

/-- Unconditional positive-orthant invariance and monotonic sum-SE ascent of Algorithm 1
(`optIterate` with `posLineSearchStep`) directly from per-user reduced SVD `IsUserReducedSVD`,
nonzero active singular values, `0 < totalAntennas L`, `σ ≠ 0`, `0 < P`, and `0 ≤ B`. -/
theorem optIterate_pos_and_monotone_of_isUserReducedSVD {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (dir : (((Σ k, Fin (L k)) → ℝ) →L[ℝ] ℝ) → ((Σ k, Fin (L k)) → ℝ))
    (tol : OptTolerances) (N : ℕ) {σ P B : ℝ}
    (hL : 0 < totalAntennas L) (hσ : σ ≠ 0) (hP : 0 < P) (hB : 0 ≤ B)
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0) :
    let V₀ := truncRightSing V hLR
    let s₀ : (Σ k, Fin (L k)) → ℝ := fun kl ↦ truncSingVals s hLR kl.1 kl.2
    let J := optObjective V₀ H σ P
    let r₀ := optInitReg s₀ (totalAntennas L) σ P
    (∀ kl, 0 < optIterate J dir (posLineSearchStep J B) tol N r₀ kl) ∧
      J r₀ ≤ J (optIterate J dir (posLineSearchStep J B) tol N r₀) := by
  have hNe : Nonempty (Σ k, Fin (L k)) :=
    Fintype.card_pos_iff.mp (by rw [card_sigma_fin]; exact hL)
  exact optIterate_pos_and_monotone H (truncRightSing V hLR)
    (fun kl ↦ truncSingVals s hLR kl.1 kl.2) dir tol N hL hσ hP hB
    (fun kl ↦ hs kl.1 kl.2) (truncRightSing_ne_zero hLR hSVD hNe)
    (fun _ hr ↦ svd_channel_mulVec_paramRZF_ne_zero hLR hSVD hs hr hP)

end Algorithm1

/-! ### History-dependent L-BFGS two-loop recursion for Algorithm 1 -/

section LBFGS

private lemma dotProduct_self_pos_of_ne_zero {ιL : Type*} [Fintype ιL]
    {q : ιL → ℝ} (hq : q ≠ 0) : 0 < q ⬝ᵥ q := by
  have hsq : ∀ l : ιL, 0 ≤ q l * q l := fun l ↦ mul_self_nonneg (q l)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hsq l) fun h0 ↦ hq ?_
  ext l
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hsq i).mp h0.symm l (Finset.mem_univ l))

/-- Initial Hessian-inverse scaling factor `γ₀ = (s₀ ⬝ᵥ y₀) / (y₀ ⬝ᵥ y₀)` (defaulting to `1`
when history is empty or non-positive) for the L-BFGS two-loop recursion. -/
@[expose]
noncomputable def lbfgsInitScale {ιL : Type*} [Fintype ιL]
    (hist : List ((ιL → ℝ) × (ιL → ℝ))) : ℝ :=
  match hist with
  | [] => 1
  | (s, y) :: _ => if 0 < s ⬝ᵥ y ∧ 0 < y ⬝ᵥ y then (s ⬝ᵥ y) / (y ⬝ᵥ y) else 1

/-- Positivity of `lbfgsInitScale`. -/
theorem lbfgsInitScale_pos {ιL : Type*} [Fintype ιL]
    (hist : List ((ιL → ℝ) × (ιL → ℝ))) : 0 < lbfgsInitScale hist := by
  cases hist with
  | nil => exact one_pos
  | cons p rest =>
    dsimp [lbfgsInitScale]
    split_ifs with h
    · exact div_pos h.1 h.2
    · exact one_pos

/-- Two-loop L-BFGS inverse-Hessian-vector product `H_k q` with initial scalar `γ` and curvature
history `hist` (most recent pair `(s, y)` first). -/
@[expose]
noncomputable def lbfgsTwoLoopWithGamma {ιL : Type*} [Fintype ιL] (γ : ℝ) :
    List ((ιL → ℝ) × (ιL → ℝ)) → (ιL → ℝ) → (ιL → ℝ)
  | [], q => γ • q
  | (s, y) :: rest, q =>
    let ρ := (s ⬝ᵥ y)⁻¹
    let α := ρ * (s ⬝ᵥ q)
    let q' := q - α • y
    let z' := lbfgsTwoLoopWithGamma γ rest q'
    let β := ρ * (y ⬝ᵥ z')
    z' + (α - β) • s

private lemma lbfgsTwoLoopWithGamma_dot_eq {ιL : Type*} [Fintype ιL]
    (γ : ℝ) (s y : ιL → ℝ) (rest : List ((ιL → ℝ) × (ιL → ℝ))) (q : ιL → ℝ) :
    q ⬝ᵥ lbfgsTwoLoopWithGamma γ ((s, y) :: rest) q =
      (q - ((s ⬝ᵥ y)⁻¹ * (s ⬝ᵥ q)) • y) ⬝ᵥ
          lbfgsTwoLoopWithGamma γ rest (q - ((s ⬝ᵥ y)⁻¹ * (s ⬝ᵥ q)) • y) +
        (s ⬝ᵥ y)⁻¹ * (s ⬝ᵥ q) ^ 2 := by
  dsimp [lbfgsTwoLoopWithGamma]
  set ρ : ℝ := (s ⬝ᵥ y)⁻¹
  set α : ℝ := ρ * (s ⬝ᵥ q)
  set z' : ιL → ℝ := lbfgsTwoLoopWithGamma γ rest (q - α • y)
  set β : ℝ := ρ * (y ⬝ᵥ z')
  dsimp [α, β]
  rw [dotProduct_add, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm q s, dotProduct_comm y z']
  ring

/-- Positive definiteness of the two-loop L-BFGS operator: for `0 < γ`, any curvature-valid
history (`∀ p ∈ hist, 0 < p.1 ⬝ᵥ p.2`), and `q ≠ 0`, `0 < q ⬝ᵥ lbfgsTwoLoopWithGamma γ hist q`. -/
theorem lbfgsTwoLoopWithGamma_dot_pos {ιL : Type*} [Fintype ιL] {γ : ℝ} (hγ : 0 < γ) :
    ∀ {hist : List ((ιL → ℝ) × (ιL → ℝ))}, (∀ p ∈ hist, 0 < p.1 ⬝ᵥ p.2) →
      ∀ {q : ιL → ℝ}, q ≠ 0 → 0 < q ⬝ᵥ lbfgsTwoLoopWithGamma γ hist q
  | [], _, q, hq => by
    rw [lbfgsTwoLoopWithGamma, dotProduct_smul, smul_eq_mul]
    exact mul_pos hγ (dotProduct_self_pos_of_ne_zero hq)
  | (s, y) :: rest, hCurv, q, hq => by
    have hsy : 0 < s ⬝ᵥ y := hCurv (s, y) List.mem_cons_self
    have hRest : ∀ p ∈ rest, 0 < p.1 ⬝ᵥ p.2 :=
      fun p hp ↦ hCurv p (List.mem_cons_of_mem (s, y) hp)
    rw [lbfgsTwoLoopWithGamma_dot_eq]
    set α : ℝ := (s ⬝ᵥ y)⁻¹ * (s ⬝ᵥ q)
    set q' : ιL → ℝ := q - α • y
    by_cases hq' : q' = 0
    · have hq_eq : q = α • y := sub_eq_zero.mp hq'
      have hα_ne : α ≠ 0 := by
        intro hα0
        apply hq
        rw [hq_eq, hα0, zero_smul]
      have hsq_ne : s ⬝ᵥ q ≠ 0 := right_ne_zero_of_mul hα_ne
      have hTermPos : 0 < (s ⬝ᵥ y)⁻¹ * (s ⬝ᵥ q) ^ 2 :=
        mul_pos (inv_pos.mpr hsy) (sq_pos_of_ne_zero hsq_ne)
      rw [hq', zero_dotProduct, zero_add]
      exact hTermPos
    · have hRec := lbfgsTwoLoopWithGamma_dot_pos hγ hRest hq'
      have hTermNN : 0 ≤ (s ⬝ᵥ y)⁻¹ * (s ⬝ᵥ q) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hsy.le) (sq_nonneg _)
      linarith

/-- History-dependent L-BFGS ascent direction `lbfgsTwoLoopWithGamma (lbfgsInitScale hist) hist g`.
-/
@[expose]
noncomputable def lbfgsDirection {ιL : Type*} [Fintype ιL]
    (hist : List ((ιL → ℝ) × (ιL → ℝ))) (g : ιL → ℝ) : ιL → ℝ :=
  lbfgsTwoLoopWithGamma (lbfgsInitScale hist) hist g

/-- With empty history, `lbfgsDirection` coincides with steepest ascent `g`. -/
@[simp]
theorem lbfgsDirection_nil {ιL : Type*} [Fintype ιL] (g : ιL → ℝ) :
    lbfgsDirection [] g = g := by
  simp [lbfgsDirection, lbfgsTwoLoopWithGamma, lbfgsInitScale]

/-- For any curvature-valid history (`∀ p ∈ hist, 0 < p.1 ⬝ᵥ p.2`) and nonzero gradient vector `g`,
the L-BFGS direction satisfies `0 < g ⬝ᵥ lbfgsDirection hist g`. -/
theorem lbfgsDirection_dot_pos {ιL : Type*} [Fintype ιL]
    {hist : List ((ιL → ℝ) × (ιL → ℝ))} (hCurv : ∀ p ∈ hist, 0 < p.1 ⬝ᵥ p.2)
    {g : ιL → ℝ} (hg : g ≠ 0) :
    0 < g ⬝ᵥ lbfgsDirection hist g :=
  lbfgsTwoLoopWithGamma_dot_pos (lbfgsInitScale_pos hist) hCurv hg

/-- Curvature-guarded limited-memory history update keeping at most `mem` recent `(s, y)` pairs
satisfying `0 < s ⬝ᵥ y`. -/
@[expose]
noncomputable def lbfgsUpdateHistory {ιL : Type*} [Fintype ιL] (mem : ℕ)
    (hist : List ((ιL → ℝ) × (ιL → ℝ))) (s y : ιL → ℝ) : List ((ιL → ℝ) × (ιL → ℝ)) :=
  if 0 < s ⬝ᵥ y then ((s, y) :: hist).take mem else hist

/-- Curvature invariance of `lbfgsUpdateHistory`: if every pair in `hist` satisfies
`0 < p.1 ⬝ᵥ p.2`, then every pair in `lbfgsUpdateHistory mem hist s y` also satisfies
`0 < p.1 ⬝ᵥ p.2`. -/
theorem lbfgsUpdateHistory_curv {ιL : Type*} [Fintype ιL] (mem : ℕ)
    {hist : List ((ιL → ℝ) × (ιL → ℝ))} (hCurv : ∀ p ∈ hist, 0 < p.1 ⬝ᵥ p.2)
    (s y : ιL → ℝ) :
    ∀ p ∈ lbfgsUpdateHistory mem hist s y, 0 < p.1 ⬝ᵥ p.2 := by
  intro p hp
  dsimp [lbfgsUpdateHistory] at hp
  split_ifs at hp with hsy
  · have hp' := List.mem_of_mem_take hp
    rcases List.mem_cons.mp hp' with rfl | hpRest
    · exact hsy
    · exact hCurv p hpRest
  · exact hCurv p hp

/-- Strict line-search improvement along the history-dependent L-BFGS direction whenever `0 < B`,
`∀ l, 0 < r l`, `J` is continuous on `{x | ∀ l, 0 < x l}` and differentiable at `r`,
`fderiv ℝ J r ≠ 0`, and `hist` satisfies the curvature condition. -/
theorem posLineSearchStep_lbfgs_strict_ascent {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) {B : ℝ} (hB : 0 < B) {r : ιL → ℝ} (hr : ∀ l, 0 < r l)
    {hist : List ((ιL → ℝ) × (ιL → ℝ))} (hCurv : ∀ p ∈ hist, 0 < p.1 ⬝ᵥ p.2)
    (hJ_cont : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l})
    (hJ_diff : DifferentiableAt ℝ J r) (hGrad : fderiv ℝ J r ≠ 0) :
    J r < J (r + posLineSearchStep J B r
        (lbfgsDirection hist (steepestAscentDir (fderiv ℝ J r))) •
      lbfgsDirection hist (steepestAscentDir (fderiv ℝ J r))) :=
  posLineSearchStep_strict_ascent_of_dot_pos J hB hr _ hJ_cont hJ_diff
    (lbfgsDirection_dot_pos hCurv (steepestAscentDir_ne_zero hGrad))

/-- Auxiliary recursive `N`-step L-BFGS iterate for Algorithm 1 carrying limited-memory curvature
history `hist` (updating `(s_n, y_n) = (r_{n+1} - r_n, g_n - g_{n+1})` for maximization of `J`).
-/
@[expose]
noncomputable def optLBFGSIterateAux {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) :
    ℕ → (ιL → ℝ) → List ((ιL → ℝ) × (ιL → ℝ)) → (ιL → ℝ)
  | 0, r, _ => r
  | n + 1, r, hist =>
    let g := fderiv ℝ J r
    if ‖g‖ ≤ tol.gradTol then r
    else
      let gVec := steepestAscentDir g
      let d := lbfgsDirection hist gVec
      let α := step r d
      let rNext := r + α • d
      if |J rNext - J r| ≤ tol.changeTol ∧ ‖rNext - r‖ ≤ tol.changeTol then rNext
      else
        let gNextVec := steepestAscentDir (fderiv ℝ J rNext)
        let histNext := lbfgsUpdateHistory mem hist (rNext - r) (gVec - gNextVec)
        optLBFGSIterateAux J step tol mem n rNext histNext

/-- Base case (`N = 0`) of `optLBFGSIterateAux`. -/
@[simp, grind =]
theorem optLBFGSIterateAux_zero {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) (r : ιL → ℝ) (hist : List ((ιL → ℝ) × (ιL → ℝ))) :
    optLBFGSIterateAux J step tol mem 0 r hist = r := rfl

/-- Recursive step (`N = n + 1`) of `optLBFGSIterateAux`. -/
theorem optLBFGSIterateAux_succ {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem n : ℕ) (r : ιL → ℝ) (hist : List ((ιL → ℝ) × (ιL → ℝ))) :
    optLBFGSIterateAux J step tol mem (n + 1) r hist =
      let g := fderiv ℝ J r
      if ‖g‖ ≤ tol.gradTol then r
      else
        let gVec := steepestAscentDir g
        let d := lbfgsDirection hist gVec
        let α := step r d
        let rNext := r + α • d
        if |J rNext - J r| ≤ tol.changeTol ∧ ‖rNext - r‖ ≤ tol.changeTol then rNext
        else
          let gNextVec := steepestAscentDir (fderiv ℝ J rNext)
          let histNext := lbfgsUpdateHistory mem hist (rNext - r) (gVec - gNextVec)
          optLBFGSIterateAux J step tol mem n rNext histNext := rfl

/-- History-dependent `N`-step L-BFGS iterate of Algorithm 1 initialized with empty history. -/
@[expose]
noncomputable def optLBFGSIterate {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem N : ℕ) (r : ιL → ℝ) : ιL → ℝ :=
  optLBFGSIterateAux J step tol mem N r []

/-- Base case (`N = 0`) of `optLBFGSIterate`. -/
@[simp, grind =]
theorem optLBFGSIterate_zero {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) (r : ιL → ℝ) :
    optLBFGSIterate J step tol mem 0 r = r := rfl

/-- Optimal regularized precoder `W_{OPT}` produced by `N` steps of L-BFGS Algorithm 1 with
memory window `mem` initialized at `optInitReg s (totalAntennas L) σ P`. -/
@[expose]
noncomputable def optLBFGSPrecoder {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (mem N : ℕ) (σ P : ℝ) :
    Matrix (Fin T) (Σ k, Fin (L k)) ℂ :=
  paramRZF V
    (optLBFGSIterate (optObjective V H σ P) step tol mem N
      (optInitReg s (totalAntennas L) σ P)) P

/-- Definitional equality for `optLBFGSPrecoder`. -/
theorem optLBFGSPrecoder_def {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (mem N : ℕ) (σ P : ℝ) :
    optLBFGSPrecoder H V s step tol mem N σ P = paramRZF V
      (optLBFGSIterate (optObjective V H σ P) step tol mem N
        (optInitReg s (totalAntennas L) σ P)) P := rfl

/-- Entrywise evaluation of `optLBFGSPrecoder`. -/
@[simp, grind =]
theorem optLBFGSPrecoder_apply {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (mem N : ℕ) (σ P : ℝ) (t : Fin T) (kl : Σ k, Fin (L k)) :
    optLBFGSPrecoder H V s step tol mem N σ P t kl = paramRZF V
      (optLBFGSIterate (optObjective V H σ P) step tol mem N
        (optInitReg s (totalAntennas L) σ P)) P t kl := rfl

/-- L-BFGS Algorithm 1 (`optLBFGSPrecoder`) satisfies `HasPerAntennaPower` for every `N` whenever
`0 ≤ P`. -/
theorem optLBFGSPrecoder_hasPerAntennaPower {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (mem N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasPerAntennaPower (optLBFGSPrecoder H V s step tol mem N σ P) P :=
  hasPerAntennaPower_paramRZF V
    (optLBFGSIterate (optObjective V H σ P) step tol mem N
      (optInitReg s (totalAntennas L) σ P)) hP

/-- L-BFGS Algorithm 1 (`optLBFGSPrecoder`) satisfies `HasTotalPower` for every `N` whenever
`0 ≤ P`. -/
theorem optLBFGSPrecoder_hasTotalPower {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (mem N : ℕ) (σ : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    HasTotalPower (optLBFGSPrecoder H V s step tol mem N σ P) P :=
  hasTotalPower_paramRZF V
    (optLBFGSIterate (optObjective V H σ P) step tol mem N
      (optInitReg s (totalAntennas L) σ P)) hP

/-- At `N = 0` iterations, `optLBFGSPrecoder` coincides with `arzfPerAntennaPrecoder` at the
baseline ARZF regularization `arzfBaselineRegParam (totalAntennas L) σ P`. -/
theorem optLBFGSPrecoder_zero_steps {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    (H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ) (V : Matrix (Σ k, Fin (L k)) (Fin T) ℂ)
    (s : (Σ k, Fin (L k)) → ℝ)
    (step : ((Σ k, Fin (L k)) → ℝ) → ((Σ k, Fin (L k)) → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) (σ P : ℝ) :
    optLBFGSPrecoder H V s step tol mem 0 σ P =
      arzfPerAntennaPrecoder V s (arzfBaselineRegParam (totalAntennas L) σ P) P := by
  rw [optLBFGSPrecoder_def, optLBFGSIterate_zero (tol := tol), optInitReg_def,
    ← card_sigma_fin L]
  exact paramRZF_init_eq_arzfPerAntennaPrecoder V s σ P

private lemma optLBFGSIterateAux_inv_and_le {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) (Inv : (ιL → ℝ) → Prop)
    (hStep : ∀ r, Inv r → ∀ d, Inv (r + step r d • d) ∧ J r ≤ J (r + step r d • d)) :
    ∀ (N : ℕ) (r : ιL → ℝ) (hist : List ((ιL → ℝ) × (ιL → ℝ))), Inv r →
      Inv (optLBFGSIterateAux J step tol mem N r hist) ∧
        J r ≤ J (optLBFGSIterateAux J step tol mem N r hist)
  | 0, r, _, hr => ⟨hr, le_rfl⟩
  | n + 1, r, hist, hr => by
    rw [optLBFGSIterateAux_succ]
    dsimp only
    split_ifs with hg hc
    · exact ⟨hr, le_rfl⟩
    · exact hStep r hr (lbfgsDirection hist (steepestAscentDir (fderiv ℝ J r)))
    · obtain ⟨hInv1, hLe1⟩ :=
        hStep r hr (lbfgsDirection hist (steepestAscentDir (fderiv ℝ J r)))
      obtain ⟨hInv2, hLe2⟩ :=
        optLBFGSIterateAux_inv_and_le J step tol mem Inv hStep n _ _ hInv1
      exact ⟨hInv2, hLe1.trans hLe2⟩

private lemma optLBFGSIterateAux_monotone_steps {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) (Inv : (ιL → ℝ) → Prop)
    (hStep : ∀ r, Inv r → ∀ d, Inv (r + step r d • d) ∧ J r ≤ J (r + step r d • d)) :
    ∀ {m N : ℕ}, m ≤ N → ∀ (r : ιL → ℝ) (hist : List ((ιL → ℝ) × (ιL → ℝ))), Inv r →
      J (optLBFGSIterateAux J step tol mem m r hist) ≤
        J (optLBFGSIterateAux J step tol mem N r hist)
  | 0, N, _, r, hist, hr =>
    (optLBFGSIterateAux_inv_and_le J step tol mem Inv hStep N r hist hr).2
  | m + 1, 0, hmn, _, _, _ => absurd hmn (Nat.not_succ_le_zero m)
  | m + 1, n + 1, hmn, r, hist, hr => by
    rw [optLBFGSIterateAux_succ, optLBFGSIterateAux_succ]
    dsimp only
    split_ifs with hg hc
    · exact le_rfl
    · exact le_rfl
    · exact optLBFGSIterateAux_monotone_steps J step tol mem Inv hStep
        (Nat.le_of_succ_le_succ hmn) _ _ (hStep r hr _).1

/-- Step-wise monotonicity of `optLBFGSIterate` for `m ≤ N` and any invariant `Inv` preserved
with non-decreasing objective by `step`. -/
theorem optLBFGSIterate_monotone_steps {ιL : Type*} [Fintype ιL] [DecidableEq ιL]
    (J : (ιL → ℝ) → ℝ) (step : (ιL → ℝ) → (ιL → ℝ) → ℝ)
    (tol : OptTolerances) (mem : ℕ) (Inv : (ιL → ℝ) → Prop)
    (hStep : ∀ r, Inv r → ∀ d, Inv (r + step r d • d) ∧ J r ≤ J (r + step r d • d))
    {m N : ℕ} (hmn : m ≤ N) (r : ιL → ℝ) (hr : Inv r) :
    J (optLBFGSIterate J step tol mem m r) ≤ J (optLBFGSIterate J step tol mem N r) :=
  optLBFGSIterateAux_monotone_steps J step tol mem Inv hStep hmn r [] hr

/-- Step-wise monotonicity of `optLBFGSIterate` using `posLineSearchStep` on `{x | ∀ l, 0 < x l}`.
-/
theorem optLBFGSIterate_posLineSearchStep_monotone_steps {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] (J : (ιL → ℝ) → ℝ) (tol : OptTolerances) (mem : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hJ : ContinuousOn J {x : ιL → ℝ | ∀ l, 0 < x l}) {m N : ℕ} (hmn : m ≤ N)
    {r : ιL → ℝ} (hr : ∀ l, 0 < r l) :
    J (optLBFGSIterate J (posLineSearchStep J B) tol mem m r) ≤
      J (optLBFGSIterate J (posLineSearchStep J B) tol mem N r) :=
  optLBFGSIterate_monotone_steps J (posLineSearchStep J B) tol mem (fun x ↦ ∀ l, 0 < x l)
    (fun _ hx d ↦ posLineSearchStep_ascent J hB hx d hJ) hmn r hr

/-- Step-wise monotonic sum-SE ascent of history-dependent L-BFGS Algorithm 1 along
`posLineSearchStep`: directly from per-user reduced SVD `IsUserReducedSVD`, nonzero active
singular values, `0 < totalAntennas L`, `σ ≠ 0`, `0 < P`, and `0 ≤ B`, the objective is
non-decreasing in the iteration count `m ≤ N`. -/
theorem optLBFGSObjective_monotone_steps {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (tol : OptTolerances) (mem : ℕ) {m N : ℕ} (hmn : m ≤ N) {σ P B : ℝ}
    (hL : 0 < totalAntennas L) (hσ : σ ≠ 0) (hP : 0 < P) (hB : 0 ≤ B)
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0) :
    let V₀ := truncRightSing V hLR
    let s₀ : (Σ k, Fin (L k)) → ℝ := fun kl ↦ truncSingVals s hLR kl.1 kl.2
    let J := optObjective V₀ H σ P
    let r₀ := optInitReg s₀ (totalAntennas L) σ P
    J (optLBFGSIterate J (posLineSearchStep J B) tol mem m r₀) ≤
      J (optLBFGSIterate J (posLineSearchStep J B) tol mem N r₀) := by
  have hCont := continuousOn_optObjective_of_isUserReducedSVD hLR hSVD hL hs hσ hP
  have hPos := optInitReg_pos (fun kl : Σ k, Fin (L k) ↦ truncSingVals s hLR kl.1 kl.2)
    hL hσ hP (fun kl ↦ hs kl.1 kl.2)
  exact optLBFGSIterate_posLineSearchStep_monotone_steps
    (optObjective (truncRightSing V hLR) H σ P) tol mem hB hCont hmn hPos

/-- Unconditional positive-orthant invariance and monotonic sum-SE ascent of history-dependent
L-BFGS Algorithm 1 (`optLBFGSIterate` with `posLineSearchStep`) directly from per-user reduced SVD
`IsUserReducedSVD`, nonzero active singular values, `0 < totalAntennas L`, `σ ≠ 0`, `0 < P`, and
`0 ≤ B`. -/
theorem optLBFGSIterate_pos_and_monotone_of_isUserReducedSVD
    {K T : ℕ} [NeZero T] {R L : Fin K → ℕ}
    {H : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    {U : ∀ k, Matrix (Fin (R k)) (Fin (R k)) ℂ}
    {s : ∀ k, Fin (R k) → ℝ}
    {V : ∀ k, Matrix (Fin (R k)) (Fin T) ℂ}
    (hLR : ∀ k, L k ≤ R k)
    (hSVD : ∀ k, IsUserReducedSVD (H k) (U k) (s k) (V k))
    (tol : OptTolerances) (mem N : ℕ) {σ P B : ℝ}
    (hL : 0 < totalAntennas L) (hσ : σ ≠ 0) (hP : 0 < P) (hB : 0 ≤ B)
    (hs : ∀ k (l : Fin (L k)), truncSingVals s hLR k l ≠ 0) :
    let V₀ := truncRightSing V hLR
    let s₀ : (Σ k, Fin (L k)) → ℝ := fun kl ↦ truncSingVals s hLR kl.1 kl.2
    let J := optObjective V₀ H σ P
    let r₀ := optInitReg s₀ (totalAntennas L) σ P
    (∀ kl, 0 < optLBFGSIterate J (posLineSearchStep J B) tol mem N r₀ kl) ∧
      J r₀ ≤ J (optLBFGSIterate J (posLineSearchStep J B) tol mem N r₀) := by
  have hCont := continuousOn_optObjective_of_isUserReducedSVD hLR hSVD hL hs hσ hP
  have hPos := optInitReg_pos (fun kl : Σ k, Fin (L k) ↦ truncSingVals s hLR kl.1 kl.2)
    hL hσ hP (fun kl ↦ hs kl.1 kl.2)
  exact optLBFGSIterateAux_inv_and_le (optObjective (truncRightSing V hLR) H σ P)
    (posLineSearchStep (optObjective (truncRightSing V hLR) H σ P) B) tol mem
    (fun r ↦ ∀ kl, 0 < r kl)
    (fun r hr d ↦ posLineSearchStep_ascent (optObjective (truncRightSing V hLR) H σ P)
      hB hr d hCont) N _ [] hPos

end LBFGS

end Papers.arxiv_2107_00853
