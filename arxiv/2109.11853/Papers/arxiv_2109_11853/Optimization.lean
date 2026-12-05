module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.ArrivalAndStream
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Scale Optimization Sketch, Diameter Approximation, and Time Complexity

Formalizes Sections 2.2 and 2.3 of de Berg, Monemizadeh, and Zhong, *"$k$-Center Clustering with
Outliers in the Sliding-Window Model"* (`arXiv:2109.11853`, `main.tex:719-929`):

* Multi-scale sketch `MultiScaleSketch` maintaining decision sketches at geometrically spaced
  radii `ρ_i = 2^i * (Δ_min / 2)` for `0 ≤ i < ⌊log₂ σ⌋ + 2` with accuracy parameter `ε / 2`
  (repairing the ambient-center factor-of-`2` grid start `ρ_0 = Δ_min` in `main.tex:733,746,779`,
  accompanied by `counterexample_findApproximateCenters_dmin_grid`).
* Algorithm 3 (`findApproximateCenters`, `main.tex:738-751`) and Theorem `th:main`
  (`main.tex:758-762`).
* Theorem `th:diameter` (`main.tex:812-817`): reusing the `k`-center sketch for any `1 ≤ k' ≤ k`
  and for a `(1 - 2 ε)`-approximation to the outlier diameter `diam_z(P(t))`.
* Single-call fast query (`findApproximateCentersFast`) via binary search over timestamps,
  explicit distance-oracle operation bounds, and Theorem `th:main-plus-alg` (`main.tex:914-928`).

## Main definitions

* `Papers.arxiv_2109_11853.numScales`, `scaleRadius`, `MultiScaleSketch`,
  `runMultiScaleSketch`: parallel multi-scale sliding-window sketch.
* `Papers.arxiv_2109_11853.findApproximateCenters`: Algorithm 3 (`main.tex:738-751`).
* `Papers.arxiv_2109_11853.findApproximateDiameter`: outlier-diameter query.
* `Papers.arxiv_2109_11853.findApproximateCentersFast`: single-solver-call query for
  Theorem `th:main-plus-alg`.

## Main results

* `theorem_main`: Theorem `th:main` (`main.tex:758-762`), storage bound and
  `(1 + ε)`-approximation for $k$-center with `z` outliers.
* `theorem_diameter_kPrime`, `theorem_diameter`: Theorem `th:diameter` (`main.tex:812-817`).
* `theorem_main_plus_alg`: Theorem `th:main-plus-alg` (`main.tex:914-928`).
* `counterexample_findApproximateCenters_dmin_grid`: witness showing the literal `ρ_0 = Δ_min`
  grid and `< Δ_min` zero-radius reduction (`main.tex:733,746,779`) fail on `{0, 1} ⊂ ℝ`.
-/

public section

namespace Papers.arxiv_2109_11853

/-! ### Multi-scale radius grid and parallel sketch -/

/-- Number of geometric scales `⌊log₂ σ⌋ + 2`, covering `[Δ_min / 2, Δ_max]`. -/
noncomputable def numScales (dmin dmax : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (spread dmin dmax)) + 2

/-- `numScales dmin dmax` is at least `2`. -/
theorem two_le_numScales (dmin dmax : ℝ) : 2 ≤ numScales dmin dmax :=
  Nat.le_add_left 2 _

/-- `numScales dmin dmax` is at most `log₂ σ + 2` whenever `1 ≤ σ`. -/
theorem numScales_le_logb_add_two {dmin dmax : ℝ} (hσ : 1 ≤ spread dmin dmax) :
    (numScales dmin dmax : ℝ) ≤ Real.logb 2 (spread dmin dmax) + 2 := by
  have hlog : 0 ≤ Real.logb 2 (spread dmin dmax) := Real.logb_nonneg (by norm_num) hσ
  simp only [numScales, Nat.cast_add, Nat.cast_ofNat]
  linarith [Nat.floor_le hlog]

/-- Geometric scale radius `ρ_i := 2 ^ i * (Δ_min / 2)` (`ρ_0 = Δ_min / 2`). -/
@[expose] noncomputable def scaleRadius (dmin : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ i * (dmin / 2)

/-- `scaleRadius dmin 0 = dmin / 2`. -/
theorem scaleRadius_zero (dmin : ℝ) : scaleRadius dmin 0 = dmin / 2 := by
  simp [scaleRadius]

/-- `scaleRadius dmin (i + 1) = 2 * scaleRadius dmin i`. -/
theorem scaleRadius_succ (dmin : ℝ) (i : ℕ) :
    scaleRadius dmin (i + 1) = 2 * scaleRadius dmin i := by
  simp only [scaleRadius, pow_succ]
  ring

/-- `scaleRadius dmin i` is positive whenever `0 < dmin`. -/
theorem scaleRadius_pos {dmin : ℝ} (hdmin : 0 < dmin) (i : ℕ) : 0 < scaleRadius dmin i := by
  unfold scaleRadius
  positivity

/-- At the top index `numScales dmin dmax - 1`, `Δ_max < 2 * scaleRadius dmin top`. -/
theorem dmax_lt_two_mul_scaleRadius_top {dmin dmax : ℝ}
    (hdmin : 0 < dmin) (hle : dmin ≤ dmax) :
    dmax < 2 * scaleRadius dmin (numScales dmin dmax - 1) := by
  have hσ : 1 ≤ spread dmin dmax := one_le_spread_of_le hdmin hle
  have hσ_pos : 0 < spread dmin dmax := lt_of_lt_of_le zero_lt_one hσ
  set m : ℕ := Nat.floor (Real.logb 2 (spread dmin dmax)) + 1
  have hm_eq : numScales dmin dmax - 1 = m := by
    simp only [numScales, m]
    omega
  rw [hm_eq, scaleRadius]
  have hm_gt : Real.logb 2 (spread dmin dmax) < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpow : spread dmin dmax < (2 : ℝ) ^ m := by
    have h1 : (2 : ℝ) ^ Real.logb 2 (spread dmin dmax) = spread dmin dmax :=
      Real.rpow_logb (by norm_num) (by norm_num) hσ_pos
    rw [← h1, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm_gt
  have hmul : dmax < (2 : ℝ) ^ m * dmin := dmax_lt_of_spread_lt hdmin hpow
  linarith

/-- Parallel multi-scale sketch `Γ(t) = { Γ_{ρ_i, ε/2} }_{0 ≤ i < numScales}`
(`main.tex:732-734`). -/
abbrev MultiScaleSketch (X : Type*) (dmin dmax : ℝ) :=
  Fin (numScales dmin dmax) → DecisionSketch X

/-- Total number of stored points across all scales of a `MultiScaleSketch`. -/
noncomputable def MultiScaleSketch.totalStorage {X : Type*} {dmin dmax : ℝ}
    (ms : MultiScaleSketch X dmin dmax) : ℕ :=
  ∑ i : Fin (numScales dmin dmax), (ms i).storage

/-- Run all parallel decision sketches on `stream` up to time `t` using a family of
`StrictDecisionOracle`s. -/
noncomputable def runMultiScaleSketchWith {X : Type*} [PseudoMetricSpace X]
    {k z : ℕ} {dmin dmax c₀ : ℝ}
    (oracles : (i : Fin (numScales dmin dmax)) →
      StrictDecisionOracle X k z (scaleRadius dmin i.1) c₀)
    (stream : Finset (TimedPoint X)) (W ε t : ℝ) : MultiScaleSketch X dmin dmax :=
  fun i ↦ runDecisionSketch (oracles i) stream W (ε / 2) t

/-- Default unconditional multi-scale sketch valid in every metric space `X` (using
`ambientFiveOracle` with `c₀ = 5`). -/
noncomputable def runMultiScaleSketch {X : Type*} [PseudoMetricSpace X]
    (k z : ℕ) (hk : 0 < k) (dmin dmax : ℝ) (hdmin : 0 < dmin)
    (stream : Finset (TimedPoint X)) (W ε t : ℝ) : MultiScaleSketch X dmin dmax :=
  runMultiScaleSketchWith
    (fun i ↦ ambientFiveOracle k z hk (scaleRadius_pos hdmin i.1)) stream W ε t

/-- Every scale of `runMultiScaleSketchWith` satisfies `(Inv-1)`–`(Inv-5)` at parameter `ε / 2`. -/
theorem runMultiScaleSketchWith_invariants {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε c₀ : ℝ} {k z : ℕ} (t : ℝ)
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W) (hk : 0 < k)
    (hdmin : 0 < dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (oracles : (i : Fin (numScales dmin dmax)) →
      StrictDecisionOracle X k z (scaleRadius dmin i.1) c₀)
    (i : Fin (numScales dmin dmax)) :
    SketchInvariants stream W d (scaleRadius dmin i.1) (ε / 2) c₀ k z t
      (runMultiScaleSketchWith oracles stream W ε t i) :=
  runDecisionSketch_invariants hd hvalid hk (scaleRadius_pos hdmin i.1)
    (by linarith) (by linarith) (oracles i)

/-- Every scale of `runMultiScaleSketch` satisfies `(Inv-1)`–`(Inv-5)` with `c₀ = 5`. -/
theorem runMultiScaleSketch_invariants {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε : ℝ} {k : ℕ} (z : ℕ) (t : ℝ)
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W) (hk : 0 < k)
    (hdmin : 0 < dmin) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (i : Fin (numScales dmin dmax)) :
    SketchInvariants stream W d (scaleRadius dmin i.1) (ε / 2) 5 k z t
      (runMultiScaleSketch k z hk dmin dmax hdmin stream W ε t i) :=
  runMultiScaleSketchWith_invariants t hd hvalid hk hdmin hε0 hε1
    (fun j ↦ ambientFiveOracle k z hk (scaleRadius_pos hdmin j.1)) i

/-- Explicit per-scale storage cap: `k * (z + 1) * (8 * (2 * c₀ + 1) / ε) ^ d + z`. -/
@[expose] noncomputable def perScaleStorageBound (k z : ℕ) (d ε c₀ : ℝ) : ℝ :=
  (k : ℝ) * ((z : ℝ) + 1) * (8 * (2 * c₀ + 1) / ε) ^ d + (z : ℝ)

/-- Each individual scale satisfies the per-scale storage cap. -/
theorem storage_le_perScaleStorageBound {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (hε : 0 < ε)
    (hinv : SketchInvariants stream W d ρ (ε / 2) c₀ k z t sk) :
    (sk.storage : ℝ) ≤ perScaleStorageBound k z d ε c₀ := by
  have h := hinv.storage_le
  have heq : 4 * (2 * c₀ + 1) / (ε / 2) = 8 * (2 * c₀ + 1) / ε := by
    field_simp [hε.ne']
    ring
  simpa [perScaleStorageBound, heq] using h

/-- Explicit multi-scale storage bound:
`totalStorage ≤ (log₂ σ + 2) * (k * (z + 1) * (8 * (2 * c₀ + 1) / ε) ^ d + z)`
(`main.tex:759,765-766`). -/
theorem multiScaleSketch_storage_le {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε c₀ : ℝ} {k z : ℕ} {t : ℝ}
    {ms : MultiScaleSketch X dmin dmax}
    (hsp : HasSpreadBounds stream dmin dmax) (hε : 0 < ε)
    (hinv : ∀ i : Fin (numScales dmin dmax),
      SketchInvariants stream W d (scaleRadius dmin i.1) (ε / 2) c₀ k z t (ms i)) :
    (ms.totalStorage : ℝ) ≤
      (Real.logb 2 (spread dmin dmax) + 2) * perScaleStorageBound k z d ε c₀ := by
  have hper : ∀ i : Fin (numScales dmin dmax),
      ((ms i).storage : ℝ) ≤ perScaleStorageBound k z d ε c₀ :=
    fun i ↦ storage_le_perScaleStorageBound hε (hinv i)
  have hbound_nonneg : 0 ≤ perScaleStorageBound k z d ε c₀ :=
    le_trans (Nat.cast_nonneg _) (hper ⟨0, by have := two_le_numScales dmin dmax; omega⟩)
  calc (ms.totalStorage : ℝ)
      = ∑ i : Fin (numScales dmin dmax), ((ms i).storage : ℝ) := by
          simp [MultiScaleSketch.totalStorage]
    _ ≤ ∑ _i : Fin (numScales dmin dmax), perScaleStorageBound k z d ε c₀ :=
        Finset.sum_le_sum fun i _ ↦ hper i
    _ = (numScales dmin dmax : ℝ) * perScaleStorageBound k z d ε c₀ := by simp
    _ ≤ (Real.logb 2 (spread dmin dmax) + 2) * perScaleStorageBound k z d ε c₀ :=
        mul_le_mul_of_nonneg_right (numScales_le_logb_add_two hsp.one_le_spread) hbound_nonneg

/-! ### Algorithm 3 (`FindApproximateCenters`) and Theorem `th:main` -/

/-- Scan scales `0, 1, ..., numScales - 1` for the first index where `tryToCover` succeeds. -/
noncomputable def firstCoveringScale {X : Type*} [PseudoMetricSpace X] {k' z : ℕ} {c dmin dmax : ℝ}
    (solver : StaticApproxSolver X k' z c) (ε t : ℝ)
    (ms : MultiScaleSketch X dmin dmax) : Option (Fin (numScales dmin dmax) × Finset X × ℝ) := by
  classical
  let valid : Finset (Fin (numScales dmin dmax)) :=
    Finset.univ.filter fun i ↦ (tryToCover solver (scaleRadius dmin i.1) (ε / 2) t (ms i)).isSome
  exact if hne : valid.Nonempty then
    let iStar := valid.min' hne
    match tryToCover solver (scaleRadius dmin iStar.1) (ε / 2) t (ms iStar) with
    | some (C, r) => some (iStar, C, r)
    | none => none
  else
    none

/-- Algorithm 3 (`FindApproximateCenters`, `main.tex:738-751`), repaired for ambient centers by
using the grid `ρ_i = 2^i * (Δ_min / 2)` and zero-radius threshold `< Δ_min / 2`. -/
noncomputable def findApproximateCenters {X : Type*} [PseudoMetricSpace X]
    {k' z : ℕ} {c dmin dmax : ℝ}
    (solver : StaticApproxSolver X k' z c) (ε t : ℝ)
    (ms : MultiScaleSketch X dmin dmax) : Finset X × ℝ := by
  classical
  exact match firstCoveringScale solver ε t ms with
  | some (_, C, r) => if r < dmin / 2 then (C, 0) else (C, r)
  | none => (∅, 0)

/-- Core correctness theorem for Algorithm 3 (`FindApproximateCenters`), simultaneously proving
Theorem `th:main` (`k' = k, c = 1`), the `k'`-center part of Theorem `th:diameter`
(`1 ≤ k' ≤ k, c = 1`), and the approximation guarantee for any static `c`-approximation solver
(`c ≥ 1`). -/
theorem findApproximateCenters_correct {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε c₀ c : ℝ} {k k' z : ℕ} {t : ℝ}
    {ms : MultiScaleSketch X dmin dmax}
    (hk' : 0 < k') (hk_le : k' ≤ k) (hsp : HasSpreadBounds stream dmin dmax)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hinv : ∀ i : Fin (numScales dmin dmax),
      SketchInvariants stream W d (scaleRadius dmin i.1) (ε / 2) c₀ k z t (ms i))
    (solver : StaticApproxSolver X k' z c) :
    let res := findApproximateCenters solver ε t ms
    IsValidKCenterSolution k' z (activePoints stream W t) res.1 res.2 ∧
      res.2 ≤ (c + ε) * optRadius k' z (activePoints stream W t) := by
  classical
  let P := activePoints stream W t
  have hP_sub : P ⊆ stream := activePoints_subset stream W t
  -- Top scale always succeeds because `optRadius k' z P ≤ Δ_max < 2 * ρ_top`.
  let topIdx : Fin (numScales dmin dmax) :=
    ⟨numScales dmin dmax - 1, by have := two_le_numScales dmin dmax; omega⟩
  have htop_some : (tryToCover solver (scaleRadius dmin topIdx.1) (ε / 2) t (ms topIdx)).isSome =
      true := by
    have hcorr := tryToCover_correct hk' hk_le (scaleRadius_pos hsp.dmin_pos topIdx.1).le
      (by linarith) (hinv topIdx) solver
    cases hres : tryToCover solver (scaleRadius dmin topIdx.1) (ε / 2) t (ms topIdx) with
    | none =>
      rw [hres] at hcorr
      have hle_dmax : optRadius k' z P ≤ dmax := optRadius_le_dmax hk' hsp hP_sub
      have hgt_dmax := dmax_lt_two_mul_scaleRadius_top hsp.dmin_pos hsp.dmin_le_dmax
      linarith
    | some _ => rfl
  let valid : Finset (Fin (numScales dmin dmax)) :=
    Finset.univ.filter fun i ↦ (tryToCover solver (scaleRadius dmin i.1) (ε / 2) t (ms i)).isSome
  have hne : valid.Nonempty := ⟨topIdx, Finset.mem_filter.2 ⟨Finset.mem_univ _, htop_some⟩⟩
  set iStar := valid.min' hne
  have hiStar_mem : iStar ∈ valid := Finset.min'_mem valid hne
  have hiStar_some : (tryToCover solver (scaleRadius dmin iStar.1) (ε / 2) t (ms iStar)).isSome =
      true := (Finset.mem_filter.1 hiStar_mem).2
  obtain ⟨⟨C, r⟩, htry_eq⟩ := Option.isSome_iff_exists.1 hiStar_some
  have hfirst_eq : firstCoveringScale solver ε t ms = some (iStar, C, r) := by
    simp [firstCoveringScale, hne, valid, iStar, htry_eq]
  have hcorr := tryToCover_correct hk' hk_le (scaleRadius_pos hsp.dmin_pos iStar.1).le
    (by linarith) (hinv iStar) solver
  rw [htry_eq] at hcorr
  obtain ⟨hsol_exp, hrad_exp⟩ := hcorr
  -- Extract the pre-expansion facts from `htry_eq`.
  obtain ⟨htau_le, _, hC_eq, hr_eq⟩ := tryToCover_eq_some_iff.1 htry_eq
  simp only [findApproximateCenters, hfirst_eq]
  split_ifs with hr_small
  · -- Case 1: `r < dmin / 2`, so `optRadius k' z P = 0` and radius `0` is valid!
    have hopt_lt : optRadius k' z P < dmin / 2 := (optRadius_le hsol_exp).trans_lt hr_small
    have hopt_zero : optRadius k' z P = 0 :=
      (optRadius_eq_zero_or_ge_half_dmin hk' hsp hP_sub).resolve_right (not_le.2 hopt_lt)
    have hopt_S_zero : optRadius k' z (ms iStar).allPoints = 0 :=
      le_antisymm
        ((optRadius_mono_points (Or.inl hk') (hinv iStar).allPoints_subset).trans hopt_zero.le)
        (optRadius_nonneg _ _ _)
    have hrsol_zero : (solver.solve (ms iStar).allPoints).2 = 0 := by
      have hle := solver.approx (ms iStar).allPoints
      rw [hopt_S_zero, mul_zero] at hle
      exact le_antisymm hle (solver.valid _).radius_nonneg
    have h2ερ_lt : 2 * (ε / 2) * scaleRadius dmin iStar.1 < dmin := by
      have : 2 * (ε / 2) * scaleRadius dmin iStar.1 = r := by linarith
      linarith [hsp.dmin_pos]
    have hsol_S_zero : IsValidKCenterSolution k' z (ms iStar).allPoints C 0 := by
      rw [← hC_eq, ← hrsol_zero]
      exact solver.valid _
    refine ⟨cover_zero_of_tau_le (hinv iStar) hsp h2ερ_lt htau_le hsol_S_zero, ?_⟩
    rw [hopt_zero, mul_zero]
  · -- Case 2: `dmin / 2 ≤ r`. If `optRadius = 0`, we show `r < dmin / 2` (contradiction).
    push Not at hr_small
    have hopt_pos : 0 < optRadius k' z P := by
      by_contra hle0
      push Not at hle0
      have hopt0 : optRadius k' z P = 0 := le_antisymm hle0 (optRadius_nonneg _ _ _)
      let idx0 : Fin (numScales dmin dmax) := ⟨0, by have := two_le_numScales dmin dmax; omega⟩
      have h0_some : (tryToCover solver (scaleRadius dmin 0) (ε / 2) t (ms idx0)).isSome =
          true := by
        have hc0 := tryToCover_correct hk' hk_le (scaleRadius_pos hsp.dmin_pos 0).le
          (by linarith) (hinv idx0) solver
        cases hres0 : tryToCover solver (scaleRadius dmin 0) (ε / 2) t (ms idx0) with
        | none =>
          rw [hres0] at hc0
          have hpos0 := scaleRadius_pos hsp.dmin_pos 0
          linarith
        | some _ => rfl
      have hiStar_le0 : iStar ≤ idx0 :=
        Finset.min'_le valid idx0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0_some⟩)
      have hiStar_eq0 : iStar.1 = 0 := Nat.eq_zero_of_le_zero hiStar_le0
      have hr_le : r ≤ ε * (dmin / 2) := by
        rw [hopt0, hiStar_eq0, scaleRadius_zero] at hrad_exp
        linarith
      nlinarith [hsp.dmin_pos]
    have hopt_ge_half : dmin / 2 ≤ optRadius k' z P :=
      (optRadius_eq_zero_or_ge_half_dmin hk' hsp hP_sub).resolve_left hopt_pos.ne'
    have hρ_le_opt : scaleRadius dmin iStar.1 ≤ optRadius k' z P := by
      by_cases hi0 : iStar.1 = 0
      · rw [hi0, scaleRadius_zero]
        exact hopt_ge_half
      · let prevIdx : Fin (numScales dmin dmax) := ⟨iStar.1 - 1, by omega⟩
        have hprev_lt : prevIdx < iStar := Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one
        have hprev_not : prevIdx ∉ valid := fun hmem ↦
          not_le.2 hprev_lt (Finset.min'_le valid prevIdx hmem)
        have hprev_none : tryToCover solver (scaleRadius dmin prevIdx.1) (ε / 2) t (ms prevIdx) =
            none := by
          have hnot_some :
              ¬ (tryToCover solver (scaleRadius dmin prevIdx.1) (ε / 2) t (ms prevIdx)).isSome =
                true := fun hs ↦ hprev_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
          cases hres : tryToCover solver (scaleRadius dmin prevIdx.1) (ε / 2) t (ms prevIdx) with
          | none => rfl
          | some _ => exact absurd (by simp [hres]) hnot_some
        have hprev_corr := tryToCover_correct hk' hk_le
          (scaleRadius_pos hsp.dmin_pos prevIdx.1).le (by linarith) (hinv prevIdx) solver
        rw [hprev_none] at hprev_corr
        have hdouble : 2 * scaleRadius dmin prevIdx.1 = scaleRadius dmin iStar.1 := by
          have hsucc : prevIdx.1 + 1 = iStar.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
          rw [← scaleRadius_succ, hsucc]
        linarith
    refine ⟨hsol_exp, ?_⟩
    have hmul : 2 * (ε / 2) * scaleRadius dmin iStar.1 ≤ ε * optRadius k' z P := by nlinarith
    linarith

/-- **Theorem `th:main` (`main.tex:758-762`)**:
The multi-scale sketch uses `≤ (log₂ σ + 2) * (k (z + 1) (88 / ε)^d + z)` storage
(`O((k (z + 1) / ε^d) log σ)`), and `FindApproximateCenters` reports a valid `(1 + ε)`-approximate
solution to the $k$-center problem with `z` outliers on `P(t)`. -/
theorem theorem_main {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε : ℝ} {k z : ℕ} {t : ℝ}
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W)
    (hsp : HasSpreadBounds stream dmin dmax) (hk : 0 < k)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (exactSolver : StaticApproxSolver X k z 1) :
    let ms := runMultiScaleSketch k z hk dmin dmax hsp.dmin_pos stream W ε t
    let res := findApproximateCenters exactSolver ε t ms
    (ms.totalStorage : ℝ) ≤
        (Real.logb 2 (spread dmin dmax) + 2) * perScaleStorageBound k z d ε 5 ∧
      IsValidKCenterSolution k z (activePoints stream W t) res.1 res.2 ∧
      res.2 ≤ (1 + ε) * optRadius k z (activePoints stream W t) := by
  have hinv := fun i ↦ runMultiScaleSketch_invariants (dmax := dmax) z t hd hvalid hk
    hsp.dmin_pos hε0 hε1.le i
  have hst := multiScaleSketch_storage_le hsp hε0 hinv
  have hcorr := findApproximateCenters_correct hk le_rfl hsp hε0 hε1 hinv exactSolver
  exact ⟨hst, hcorr.1, hcorr.2⟩

/-- **Discrepancy counterexample for Algorithm 3 (`main.tex:733,746,779`)**:
On `X = ℝ` with `k = 1`, `z = 0`, `Δ_min = 1`, `Δ_max = 2`, `ε = 1 / 4`, and `P(t) = {0, 1}`:
1. `opt_{1,0}(P(t)) = 1 / 2 < Δ_min = 1`, refuting the assertion `opt_{k,z}(P(t)) ≥ Δ_min`
   at `main.tex:779`.
2. With the paper's grid start `ρ_0 = Δ_min = 1` and parameter `ε / 2 = 1 / 8`, expanding the
   optimal ball `closedBall (1 / 2) (1 / 2)` by `2 (ε / 2) ρ_0 = 1 / 4` yields radius `3 / 4 < 1`.
   Line 6–7 of Algorithm 3 (`main.tex:746-747`) then reduces the radius to `0`, outputting
   `closedBall (1 / 2) 0`, which is NOT a valid cover of `P(t)`.
3. Even without line 6–7, for `ε = 1 / 2`, expanding by `2 (ε / 2) ρ_0 = 1 / 2` yields radius
   `1 > (1 + 1 / 2) * (1 / 2) = 3 / 4`, violating the `(1 + ε)`-approximation ratio. -/
theorem counterexample_findApproximateCenters_dmin_grid :
    ∃ stream : Finset (TimedPoint ℝ),
      ValidStream stream 10 ∧
      HasSpreadBounds stream 1 2 ∧
      optRadius 1 0 (activePoints stream 10 5) = 1 / 2 ∧
      optRadius 1 0 (activePoints stream 10 5) + 2 * ((1 / 4 : ℝ) / 2) * 1 < 1 ∧
      ¬ CoversWithOutliers (activePoints stream 10 5) {(1 / 2 : ℝ)} 0 0 ∧
      (1 + (1 / 2 : ℝ)) * optRadius 1 0 (activePoints stream 10 5) <
        optRadius 1 0 (activePoints stream 10 5) + 2 * ((1 / 2 : ℝ) / 2) * 1 := by
  classical
  let p₁ : TimedPoint ℝ := ⟨0, 1⟩
  let p₂ : TimedPoint ℝ := ⟨1, 2⟩
  let stream : Finset (TimedPoint ℝ) := {p₁, p₂}
  have hact : activePoints stream 10 5 = stream := by
    ext p
    simp only [mem_activePoints, stream, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by norm_num [p₁], by linarith [expTime_sub_arrTime 10 p₁]⟩
      · exact ⟨Or.inr rfl, by norm_num [p₂], by linarith [expTime_sub_arrTime 10 p₂]⟩
  have hopt : optRadius 1 0 (activePoints stream 10 5) = 1 / 2 := by
    rw [hact]
    refine le_antisymm ?_ ?_
    · refine optRadius_le (C := {(1 / 2 : ℝ)})
        ⟨by norm_num, by simp, coversWithOutliers_iff.2 ⟨∅, Finset.empty_subset _, le_rfl, ?_⟩⟩
      intro p hp _
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp
      refine ⟨1 / 2, Finset.mem_singleton_self _, ?_⟩
      rcases hp with rfl | rfl <;> norm_num [p₁, p₂, Real.dist_eq]
    · refine le_optRadius (Or.inl zero_lt_one) fun C r hsol ↦ ?_
      obtain ⟨O, -, hO0, hcov⟩ := coversWithOutliers_iff.1 hsol.covers
      have hO_empty : O = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hO0)
      subst hO_empty
      obtain ⟨c₁, hc₁, h1⟩ := hcov p₁ (by simp [stream]) (Finset.notMem_empty _)
      obtain ⟨c₂, hc₂, h2⟩ := hcov p₂ (by simp [stream]) (Finset.notMem_empty _)
      have hc_eq : c₁ = c₂ := Finset.card_le_one.1 hsol.card_le c₁ hc₁ c₂ hc₂
      rw [← hc_eq] at h2
      have htri : dist p₁.point p₂.point ≤ dist p₁.point c₁ + dist c₁ p₂.point :=
        dist_triangle _ _ _
      rw [dist_comm c₁ p₂.point] at htri
      have hd12 : dist p₁.point p₂.point = 1 := by norm_num [p₁, p₂, Real.dist_eq]
      linarith
  refine ⟨stream, ?_, ?_, hopt, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · intro p hp q hq heq
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        first | rfl | (norm_num [p₁, p₂] at heq)
    · intro p hp q hq heq
      have hexp := expTime_sub_arrTime 10 q
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        (dsimp only [p₁, p₂] at heq hexp; linarith)
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro p hp q hq hne
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hne
      · norm_num [p₁, p₂, Real.dist_eq]
      · norm_num [p₁, p₂, Real.dist_eq]
      · exact absurd rfl hne
    · intro p hp q hq
      simp only [stream, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        norm_num [p₁, p₂, Real.dist_eq]
  · rw [hopt]; norm_num
  · rw [hact, coversWithOutliers_iff]
    rintro ⟨O, -, hO0, hcov⟩
    have hO_empty : O = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hO0)
    subst hO_empty
    obtain ⟨c, hc, hdist⟩ := hcov p₁ (by simp [stream]) (Finset.notMem_empty _)
    simp only [Finset.mem_singleton] at hc
    rw [hc] at hdist
    norm_num [p₁, Real.dist_eq] at hdist
  · rw [hopt]; norm_num

/-! ### Theorem `th:diameter` (`main.tex:802-854`) -/

/-- **Theorem `th:diameter` (Part 1, `main.tex:813-814`)**:
The `k`-center multi-scale sketch simultaneously yields a `(1 + ε)`-approximation for the
`k'`-center problem with `z` outliers for any `1 ≤ k' ≤ k`. -/
theorem theorem_diameter_kPrime {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε : ℝ} {k k' z : ℕ} {t : ℝ}
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W)
    (hsp : HasSpreadBounds stream dmin dmax) (hk' : 0 < k') (hk_le : k' ≤ k)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (exactSolver : StaticApproxSolver X k' z 1) :
    let ms := runMultiScaleSketch k z (lt_of_lt_of_le hk' hk_le) dmin dmax
      hsp.dmin_pos stream W ε t
    let res := findApproximateCenters exactSolver ε t ms
    IsValidKCenterSolution k' z (activePoints stream W t) res.1 res.2 ∧
      res.2 ≤ (1 + ε) * optRadius k' z (activePoints stream W t) := by
  have hk : 0 < k := lt_of_lt_of_le hk' hk_le
  have hinv := fun i ↦ runMultiScaleSketch_invariants (dmax := dmax) z t hd hvalid hk
    hsp.dmin_pos hε0 hε1.le i
  exact findApproximateCenters_correct hk' hk_le hsp hε0 hε1 hinv exactSolver

/-- Decision query for the diameter problem with `z` outliers (`main.tex:831-834`). -/
noncomputable def tryToCoverDiameter {X : Type*} [PseudoMetricSpace X]
    (ρ t : ℝ) (z : ℕ) (sk : DecisionSketch X) : Option ℝ := by
  classical
  let D := diamWithOutliers z sk.allPoints
  exact if t < sk.tau ∨ 2 * ρ < D then none else some D

/-- Decision correctness lemma for the diameter problem (`main.tex:834-851`). -/
theorem tryToCoverDiameter_correct {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d ρ ε c₀ : ℝ} {k z : ℕ} {t : ℝ}
    {sk : DecisionSketch X} (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hinv : SketchInvariants stream W d ρ ε c₀ k z t sk) :
    match tryToCoverDiameter ρ t z sk with
    | none => 2 * ρ < diamWithOutliers z (activePoints stream W t)
    | some D =>
        diamWithOutliers z (activePoints stream W t) - 4 * ε * ρ ≤ D ∧
          D ≤ diamWithOutliers z (activePoints stream W t) := by
  classical
  let P := activePoints stream W t
  simp only [tryToCoverDiameter]
  split_ifs with hno
  · rcases hno with htau | hgt
    · exact lt_of_lt_of_le (hinv.inv1 t le_rfl htau) (optRadius_le_diamWithOutliers hk P)
    · exact lt_of_lt_of_le hgt (diamWithOutliers_mono hinv.allPoints_subset)
  · push Not at hno
    refine ⟨?_, diamWithOutliers_mono hinv.allPoints_subset⟩
    -- Take an optimal outlier set `Q_S ⊆ S(t)` (`|Q_S| ≤ z`) attaining `diam_z(S(t))`.
    obtain ⟨Qs, hQs_sub, hQs_card, hQs_eq⟩ := exists_outlier_set_eq_diamWithOutliers z sk.allPoints
    -- Every `p ∈ P \ Qs` is within `2 ε ρ` of some surviving point `p' ∈ S(t) \ Qs`.
    have hclose : ∀ p ∈ P, p ∉ Qs →
        ∃ p' ∈ sk.allPoints, p' ∉ Qs ∧ dist p.point p'.point ≤ 2 * ε * ρ := by
      intro p hp hpQs
      by_cases hpS : p ∈ sk.allPoints
      · exact ⟨p, hpS, hpQs, by rw [dist_self]; positivity⟩
      · have hexp_gt : sk.tau < expTime W p := lt_of_le_of_lt hno.1 (mem_activePoints.1 hp).2.2
        rcases hinv.inv4 p hp hpS with hle | ⟨b, hb, hpb, hfull, -⟩
        · exact absurd hexp_gt (not_lt.2 hle)
        · have hex_q : ∃ q ∈ sk.rep b, q ∉ Qs := by
            by_contra hall
            push Not at hall
            have := (Finset.card_le_card hall).trans hQs_card
            omega
          obtain ⟨q, hqb, hqQs⟩ := hex_q
          have hqS : q ∈ sk.allPoints :=
            DecisionSketch.mem_allPoints.2 (Or.inl (DecisionSketch.mem_pIn.2 ⟨b, hb, hqb⟩))
          have hqb_dist : dist q.point b ≤ ε * ρ := (hinv.inv3_mem b hb q hqb).2
          refine ⟨q, hqS, hqQs, ?_⟩
          calc dist p.point q.point ≤ dist p.point b + dist b q.point := dist_triangle _ _ _
            _ = dist p.point b + dist q.point b := by rw [dist_comm b q.point]
            _ ≤ ε * ρ + ε * ρ := add_le_add hpb hqb_dist
            _ = 2 * ε * ρ := by ring
    have hdiam_le : subsetDiffDiam P Qs ≤ diamWithOutliers z sk.allPoints + 4 * ε * ρ := by
      have hnn : 0 ≤ diamWithOutliers z sk.allPoints + 4 * ε * ρ := by
        linarith [diamWithOutliers_nonneg z sk.allPoints, mul_nonneg hε hρ]
      refine subsetDiffDiam_le hnn fun p hp hpQs q hq hqQs ↦ ?_
      obtain ⟨p', hp'S, hp'Qs, hpp'⟩ := hclose p hp hpQs
      obtain ⟨q', hq'S, hq'Qs, hqq'⟩ := hclose q hq hqQs
      have hp'q' : dist p'.point q'.point ≤ diamWithOutliers z sk.allPoints := by
        rw [← hQs_eq]
        exact dist_le_subsetDiffDiam hp'S hp'Qs hq'S hq'Qs
      calc dist p.point q.point
          ≤ dist p.point p'.point + dist p'.point q.point := dist_triangle _ _ _
        _ ≤ dist p.point p'.point + (dist p'.point q'.point + dist q'.point q.point) :=
            add_le_add le_rfl (dist_triangle _ _ _)
        _ = dist p.point p'.point + (dist p'.point q'.point + dist q.point q'.point) := by
            rw [dist_comm q'.point q.point]
        _ ≤ 2 * ε * ρ + (diamWithOutliers z sk.allPoints + 2 * ε * ρ) :=
            add_le_add hpp' (add_le_add hp'q' hqq')
        _ = diamWithOutliers z sk.allPoints + 4 * ε * ρ := by ring
    have hP_le : diamWithOutliers z P ≤ subsetDiffDiam P Qs :=
      diamWithOutliers_le (hQs_sub.trans hinv.allPoints_subset) hQs_card
    linarith

/-- Optimization query for `diam_z(P(t))` using the multi-scale `k`-center sketch
(`main.tex:851-853`). -/
noncomputable def findApproximateDiameter {X : Type*} [PseudoMetricSpace X]
    {dmin dmax : ℝ} (t : ℝ) (z : ℕ) (ms : MultiScaleSketch X dmin dmax) : ℝ := by
  classical
  let valid : Finset (Fin (numScales dmin dmax)) :=
    Finset.univ.filter fun i ↦ (tryToCoverDiameter (scaleRadius dmin i.1) t z (ms i)).isSome
  exact if hne : valid.Nonempty then
    let iStar := valid.min' hne
    (tryToCoverDiameter (scaleRadius dmin iStar.1) t z (ms iStar)).getD 0
  else
    0

/-- **Theorem `th:diameter` (Part 2, `main.tex:815-816`)**:
The `k`-center multi-scale sketch (`k ≥ 1`) provides a `(1 - 2 ε)`-approximation to `diam_z(P(t))`:
`(1 - 2 ε) * diam_z(P(t)) ≤ D ≤ diam_z(P(t))`. -/
theorem theorem_diameter {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε : ℝ} {k z : ℕ} {t : ℝ}
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W)
    (hsp : HasSpreadBounds stream dmin dmax) (hk : 0 < k)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ms := runMultiScaleSketch k z hk dmin dmax hsp.dmin_pos stream W ε t
    let D := findApproximateDiameter t z ms
    (1 - 2 * ε) * diamWithOutliers z (activePoints stream W t) ≤ D ∧
      D ≤ diamWithOutliers z (activePoints stream W t) := by
  classical
  let P := activePoints stream W t
  let ms := runMultiScaleSketch k z hk dmin dmax hsp.dmin_pos stream W ε t
  have hinv := fun i ↦ runMultiScaleSketch_invariants (dmax := dmax) z t hd hvalid hk
    hsp.dmin_pos hε0 hε1.le i
  let topIdx : Fin (numScales dmin dmax) :=
    ⟨numScales dmin dmax - 1, by have := two_le_numScales dmin dmax; omega⟩
  have htop_some : (tryToCoverDiameter (scaleRadius dmin topIdx.1) t z (ms topIdx)).isSome =
      true := by
    have hcorr := tryToCoverDiameter_correct hk (scaleRadius_pos hsp.dmin_pos topIdx.1).le
      (by linarith) (hinv topIdx)
    cases hres : tryToCoverDiameter (scaleRadius dmin topIdx.1) t z (ms topIdx) with
    | none =>
      rw [hres] at hcorr
      have hle_dmax := diamWithOutliers_le_dmax (z := z) hsp (activePoints_subset stream W t)
      have hgt_dmax := dmax_lt_two_mul_scaleRadius_top hsp.dmin_pos hsp.dmin_le_dmax
      linarith
    | some _ => rfl
  let valid : Finset (Fin (numScales dmin dmax)) :=
    Finset.univ.filter fun i ↦ (tryToCoverDiameter (scaleRadius dmin i.1) t z (ms i)).isSome
  have hne : valid.Nonempty := ⟨topIdx, Finset.mem_filter.2 ⟨Finset.mem_univ _, htop_some⟩⟩
  set iStar := valid.min' hne
  have hiStar_some : (tryToCoverDiameter (scaleRadius dmin iStar.1) t z (ms iStar)).isSome =
      true := (Finset.mem_filter.1 (Finset.min'_mem valid hne)).2
  obtain ⟨D, htry_eq⟩ := Option.isSome_iff_exists.1 hiStar_some
  have hD_eq : findApproximateDiameter t z ms = D := by
    simp [findApproximateDiameter, valid, hne, iStar, htry_eq]
  dsimp only
  rw [hD_eq]
  have hcorr := tryToCoverDiameter_correct hk (scaleRadius_pos hsp.dmin_pos iStar.1).le
    (by linarith) (hinv iStar)
  rw [htry_eq] at hcorr
  obtain ⟨hD_lo, hD_hi⟩ := hcorr
  refine ⟨?_, hD_hi⟩
  rcases diamWithOutliers_eq_zero_or_ge_dmin (z := z) hsp (activePoints_subset stream W t) with
    hd0 | hd_ge
  · have hD_nonneg : 0 ≤ D := by
      simp only [tryToCoverDiameter] at htry_eq
      split_ifs at htry_eq
      cases htry_eq
      exact diamWithOutliers_nonneg _ _
    rw [hd0, mul_zero]
    exact hD_nonneg
  · have hρ_le_diam : scaleRadius dmin iStar.1 ≤ diamWithOutliers z P := by
      by_cases hi0 : iStar.1 = 0
      · rw [hi0, scaleRadius_zero]
        linarith [hsp.dmin_pos]
      · let prevIdx : Fin (numScales dmin dmax) := ⟨iStar.1 - 1, by omega⟩
        have hprev_lt : prevIdx < iStar := Nat.sub_lt (Nat.pos_of_ne_zero hi0) zero_lt_one
        have hprev_not : prevIdx ∉ valid := fun hmem ↦
          not_le.2 hprev_lt (Finset.min'_le valid prevIdx hmem)
        have hprev_none : tryToCoverDiameter (scaleRadius dmin prevIdx.1) t z (ms prevIdx) =
            none := by
          have hnot_some :
              ¬ (tryToCoverDiameter (scaleRadius dmin prevIdx.1) t z (ms prevIdx)).isSome =
                true := fun hs ↦ hprev_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
          cases hres : tryToCoverDiameter (scaleRadius dmin prevIdx.1) t z (ms prevIdx) with
          | none => rfl
          | some _ => exact absurd (by simp [hres]) hnot_some
        have hprev_corr := tryToCoverDiameter_correct hk
          (scaleRadius_pos hsp.dmin_pos prevIdx.1).le (by linarith) (hinv prevIdx)
        rw [hprev_none] at hprev_corr
        have hdouble : 2 * scaleRadius dmin prevIdx.1 = scaleRadius dmin iStar.1 := by
          have hsucc : prevIdx.1 + 1 = iStar.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
          rw [← scaleRadius_succ, hsucc]
        linarith
    have hmul : 4 * (ε / 2) * scaleRadius dmin iStar.1 ≤ 2 * ε * diamWithOutliers z P := by
      nlinarith
    linarith

/-! ### Time complexity and Theorem `th:main-plus-alg` (`main.tex:862-929`) -/

/-- Binary search locating an index `i*` where `p i* = true` and either `i* = 0` or
`p (i* - 1) = false`, given `p hi = true` (`O(log hi)` probes). -/
def bisectTransition (p : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    let res := if p mid then bisectTransition p lo mid else bisectTransition p mid hi
    (res.1, res.2 + 1)
  else
    (hi, 1)
termination_by hi - lo
decreasing_by
  · omega
  · omega

private theorem bisectTransition_spec (p : ℕ → Bool) (lo hi : ℕ)
    (hlt : lo < hi) (hlo : p lo = false) (hhi : p hi = true) :
    let res := bisectTransition p lo hi
    res.1 ≤ hi ∧ 0 < res.1 ∧ p res.1 = true ∧ p (res.1 - 1) = false ∧
      res.2 ≤ Nat.clog 2 (hi - lo) + 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [bisectTransition]
    split_ifs with hstep
    · dsimp only
      set mid := (lo + hi) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hd_gt1 : 1 < d := by omega
      by_cases hmid : p mid = true
      · simp only [hmid, ↓reduceIte]
        have hd1 : mid - lo < d := by omega
        have hrec := ih (mid - lo) hd1 lo mid hlo_mid hlo hmid rfl
        refine ⟨hrec.1.trans hmid_hi.le, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        have hclog : Nat.clog 2 (mid - lo) + 1 ≤ Nat.clog 2 d := by
          rw [Nat.clog_of_one_lt (by norm_num) hd_gt1]
          have hle : mid - lo ≤ (d + 2 - 1) / 2 := by omega
          exact Nat.succ_le_succ (Nat.clog_mono_right 2 hle)
        omega
      · have hmid_f : p mid = false := Bool.eq_false_iff.2 hmid
        simp only [hmid_f, Bool.false_eq_true, ↓reduceIte]
        have hd2 : hi - mid < d := by omega
        have hrec := ih (hi - mid) hd2 mid hi hmid_hi hmid_f hhi rfl
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        have hclog : Nat.clog 2 (hi - mid) + 1 ≤ Nat.clog 2 d := by
          rw [Nat.clog_of_one_lt (by norm_num) hd_gt1]
          have hle : hi - mid ≤ (d + 2 - 1) / 2 := by omega
          exact Nat.succ_le_succ (Nat.clog_mono_right 2 hle)
        omega
    · refine ⟨le_rfl, by omega, hhi, ?_, by omega⟩
      have : hi - 1 = lo := by omega
      rwa [this]

/-- Single-call fast query algorithm for Theorem `th:main-plus-alg` (`main.tex:914-928`):
locates a valid scale `i*` via binary search on timestamps `τ_i(t)` (zero static-solver calls
during search), then invokes the static `c`-approximation solver **once** on `S_{i*}(t)`. -/
noncomputable def findApproximateCentersFast {X : Type*} [PseudoMetricSpace X]
    {k z : ℕ} {c dmin dmax : ℝ}
    (solver : StaticApproxSolver X k z c) (ε t : ℝ)
    (ms : MultiScaleSketch X dmin dmax) : Finset X × ℝ × Fin (numScales dmin dmax) × ℕ := by
  classical
  let top : ℕ := numScales dmin dmax - 1
  let p : ℕ → Bool :=
    fun i ↦ if hi : i < numScales dmin dmax then decide ((ms ⟨i, hi⟩).tau ≤ t) else true
  let idxAndSteps : ℕ × ℕ :=
    if p 0 then (0, 1) else bisectTransition p 0 top
  let iRaw := min idxAndSteps.1 top
  have hi : iRaw < numScales dmin dmax := by
    have := two_le_numScales dmin dmax
    omega
  let iStar : Fin (numScales dmin dmax) := ⟨iRaw, hi⟩
  let sol := solver.solve (ms iStar).allPoints
  let rExp := sol.2 + ε * scaleRadius dmin iStar.1
  let rOut := if rExp < dmin / 2 then 0 else rExp
  exact (sol.1, rOut, iStar, idxAndSteps.2)

/-- Operation cost of handling a single departure across all scales (`O(log σ)`). -/
noncomputable def multiScaleDepartureOps (dmin dmax : ℝ) : ℕ :=
  numScales dmin dmax

/-- Operation cost of handling a single arrival across all scales (`O((k(z+1)/ε^d)^3 log σ)`),
summing `prefixSearchOps` over all `numScales` parallel sketches. -/
noncomputable def multiScaleArrivalOps {X : Type*} {dmin dmax : ℝ}
    (ms : MultiScaleSketch X dmin dmax) : ℕ :=
  ∑ i : Fin (numScales dmin dmax),
    (Finset.range ((ms i).storage + 2)).sum greedyDecisionOps

/-- **Theorem `th:main-plus-alg` (`main.tex:914-928`)**:
Summary of storage, departure time, arrival time, approximation ratio, and query complexity
for the sliding-window $k$-center sketch with `z` outliers when paired with a static
`c`-approximation solver whose running time `T` is nondecreasing in the input size `n`. -/
theorem theorem_main_plus_alg {X : Type*} [PseudoMetricSpace X]
    {stream : Finset (TimedPoint X)} {W d dmin dmax ε c : ℝ} {k z : ℕ} {t : ℝ}
    (hd : DoublingSpace X d) (hvalid : ValidStream stream W)
    (hsp : HasSpreadBounds stream dmin dmax) (hk : 0 < k)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (solver : StaticApproxSolver X k z c) (T : ℕ → ℕ) (hT_mono : Monotone T) :
    let ms := runMultiScaleSketch k z hk dmin dmax hsp.dmin_pos stream W ε t
    let M : ℝ := perScaleStorageBound k z d ε 5
    let out := findApproximateCentersFast solver ε t ms
    -- (1) Storage: `O((k(z+1)/ε^d) log σ)`
    (ms.totalStorage : ℝ) ≤ (Real.logb 2 (spread dmin dmax) + 2) * M ∧
    -- (2) Departure time: `O(log σ)`
    (multiScaleDepartureOps dmin dmax : ℝ) ≤ Real.logb 2 (spread dmin dmax) + 2 ∧
    -- (3) Arrival time: `O((k(z+1)/ε^d)^3 log σ)`
    (multiScaleArrivalOps ms : ℝ) ≤
      3 * (Real.logb 2 (spread dmin dmax) + 2) * (M + 2) ^ 3 ∧
    -- (4) Valid `(1 + ε) c`-approximate solution via 1 solver call on `n ≤ M` points
    IsValidKCenterSolution k z (activePoints stream W t) out.1 out.2.1 ∧
    out.2.1 ≤ (1 + ε) * c * optRadius k z (activePoints stream W t) ∧
    ((ms out.2.2.1).storage : ℝ) ≤ M ∧
    -- (5) Query time: single solver call `T(n) ≤ T(⌊M⌋)` + `O(log log σ)` timestamp probes
    T (ms out.2.2.1).storage ≤ T (Nat.floor M) ∧
    out.2.2.2 ≤ Nat.clog 2 (numScales dmin dmax) + 1 := by
  classical
  let P := activePoints stream W t
  have hP_sub : P ⊆ stream := activePoints_subset stream W t
  let ms := runMultiScaleSketch k z hk dmin dmax hsp.dmin_pos stream W ε t
  let M : ℝ := perScaleStorageBound k z d ε 5
  have hinv := fun i ↦ runMultiScaleSketch_invariants (dmax := dmax) z t hd hvalid hk
    hsp.dmin_pos hε0 hε1.le i
  have hper : ∀ i : Fin (numScales dmin dmax), ((ms i).storage : ℝ) ≤ M :=
    fun i ↦ storage_le_perScaleStorageBound hε0 (hinv i)
  have hM_nonneg : 0 ≤ M :=
    le_trans (Nat.cast_nonneg _) (hper ⟨0, by have := two_le_numScales dmin dmax; omega⟩)
  have hnum_le := numScales_le_logb_add_two hsp.one_le_spread
  -- (1) Storage
  have h1 : (ms.totalStorage : ℝ) ≤ (Real.logb 2 (spread dmin dmax) + 2) * M :=
    multiScaleSketch_storage_le hsp hε0 hinv
  -- (2) Departure ops
  have h2 : (multiScaleDepartureOps dmin dmax : ℝ) ≤ Real.logb 2 (spread dmin dmax) + 2 := hnum_le
  -- (3) Arrival ops
  have h3 : (multiScaleArrivalOps ms : ℝ) ≤
      3 * (Real.logb 2 (spread dmin dmax) + 2) * (M + 2) ^ 3 := by
    have hterm : ∀ i : Fin (numScales dmin dmax),
        (((Finset.range ((ms i).storage + 2)).sum greedyDecisionOps : ℕ) : ℝ) ≤
          3 * (M + 2) ^ 3 := by
      intro i
      have hnat := prefixSearchOps_le ((ms i).storage + 1)
      have hcast : (((Finset.range ((ms i).storage + 2)).sum greedyDecisionOps : ℕ) : ℝ) ≤
          3 * (((ms i).storage : ℝ) + 2) ^ 3 := by
        have hcast0 : (((Finset.range ((ms i).storage + 2)).sum greedyDecisionOps : ℕ) : ℝ) ≤
            (3 * ((ms i).storage + 1 + 1) ^ 3 : ℕ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, add_assoc] using hcast0
      have hmono : (((ms i).storage : ℝ) + 2) ^ 3 ≤ (M + 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hper i]) 3
      linarith
    calc (multiScaleArrivalOps ms : ℝ)
        = ∑ i : Fin (numScales dmin dmax),
            (((Finset.range ((ms i).storage + 2)).sum greedyDecisionOps : ℕ) : ℝ) := by
            simp [multiScaleArrivalOps]
      _ ≤ ∑ _i : Fin (numScales dmin dmax), (3 * (M + 2) ^ 3) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (numScales dmin dmax : ℝ) * (3 * (M + 2) ^ 3) := by simp
      _ ≤ (Real.logb 2 (spread dmin dmax) + 2) * (3 * (M + 2) ^ 3) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = 3 * (Real.logb 2 (spread dmin dmax) + 2) * (M + 2) ^ 3 := by ring
  -- (4) & (5) Fast single-call query correctness and probe count.
  let top : ℕ := numScales dmin dmax - 1
  have htop_lt : top < numScales dmin dmax := by have := two_le_numScales dmin dmax; omega
  have htop_pos : 0 < top := by have := two_le_numScales dmin dmax; omega
  let p : ℕ → Bool :=
    fun i ↦ if hi : i < numScales dmin dmax then decide ((ms ⟨i, hi⟩).tau ≤ t) else true
  have hp_top : p top = true := by
    simp only [p, htop_lt, ↓reduceDIte, decide_eq_true_eq]
    by_contra hlt
    push Not at hlt
    have hgt := (hinv ⟨top, htop_lt⟩).inv1 t le_rfl hlt
    have hle_dmax : optRadius k z P ≤ dmax := optRadius_le_dmax hk hsp hP_sub
    have hgt_dmax := dmax_lt_two_mul_scaleRadius_top hsp.dmin_pos hsp.dmin_le_dmax
    linarith
  let idxAndSteps : ℕ × ℕ := if p 0 then (0, 1) else bisectTransition p 0 top
  have hidx_spec : idxAndSteps.1 ≤ top ∧ p idxAndSteps.1 = true ∧
      (idxAndSteps.1 = 0 ∨ p (idxAndSteps.1 - 1) = false) ∧
      idxAndSteps.2 ≤ Nat.clog 2 (numScales dmin dmax) + 1 := by
    by_cases hp0 : p 0 = true
    · have hidx_eq : idxAndSteps = (0, 1) := by simp [idxAndSteps, hp0]
      rw [hidx_eq]
      exact ⟨Nat.zero_le _, hp0, Or.inl rfl, Nat.le_add_left 1 _⟩
    · have hp0f : p 0 = false := Bool.eq_false_iff.2 hp0
      simp only [idxAndSteps, hp0f, Bool.false_eq_true, ↓reduceIte]
      have hb := bisectTransition_spec p 0 top htop_pos hp0f hp_top
      refine ⟨hb.1, hb.2.2.1, Or.inr hb.2.2.2.1, ?_⟩
      have hclog_mono : Nat.clog 2 (top - 0) ≤ Nat.clog 2 (numScales dmin dmax) :=
        Nat.clog_mono_right 2 (by omega)
      omega
  have hiRaw_eq : min idxAndSteps.1 top = idxAndSteps.1 := Nat.min_eq_left hidx_spec.1
  have hiStar_lt : idxAndSteps.1 < numScales dmin dmax := lt_of_le_of_lt hidx_spec.1 htop_lt
  let iStar : Fin (numScales dmin dmax) := ⟨idxAndSteps.1, hiStar_lt⟩
  have htau_le : (ms iStar).tau ≤ t := by
    have h := hidx_spec.2.1
    simp only [p, hiStar_lt, ↓reduceDIte, decide_eq_true_eq] at h
    exact h
  let sol := solver.solve (ms iStar).allPoints
  let rExp := sol.2 + ε * scaleRadius dmin iStar.1
  let rOut := if rExp < dmin / 2 then 0 else rExp
  have hout_eq :
      findApproximateCentersFast solver ε t ms = (sol.1, rOut, iStar, idxAndSteps.2) := by
    simp only [findApproximateCentersFast, top, p, idxAndSteps, hiRaw_eq, iStar, sol, rExp, rOut]
  have hsol_exp : IsValidKCenterSolution k z P sol.1 rExp := by
    have h := cover_expand_of_tau_le (hinv iStar) (scaleRadius_pos hsp.dmin_pos iStar.1).le
      (by linarith) htau_le (solver.valid (ms iStar).allPoints)
    have heq : sol.2 + 2 * (ε / 2) * scaleRadius dmin iStar.1 = rExp := by ring
    rwa [heq] at h
  have hsol_approx : sol.2 ≤ c * optRadius k z P := by
    have hmono : optRadius k z (ms iStar).allPoints ≤ optRadius k z P :=
      optRadius_mono_points (Or.inl hk) (hinv iStar).allPoints_subset
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one solver.c_ge_one
    exact (solver.approx _).trans (mul_le_mul_of_nonneg_left hmono hc_pos.le)
  have h4_valid_approx : IsValidKCenterSolution k z P sol.1 rOut ∧
      rOut ≤ (1 + ε) * c * optRadius k z P := by
    simp only [rOut]
    split_ifs with hr_small
    · have hopt_lt : optRadius k z P < dmin / 2 := (optRadius_le hsol_exp).trans_lt hr_small
      have hopt_zero : optRadius k z P = 0 :=
        (optRadius_eq_zero_or_ge_half_dmin hk hsp hP_sub).resolve_right (not_le.2 hopt_lt)
      have hopt_S_zero : optRadius k z (ms iStar).allPoints = 0 :=
        le_antisymm
          ((optRadius_mono_points (Or.inl hk) (hinv iStar).allPoints_subset).trans hopt_zero.le)
          (optRadius_nonneg _ _ _)
      have hrsol_zero : sol.2 = 0 := by
        have hle := solver.approx (ms iStar).allPoints
        rw [hopt_S_zero, mul_zero] at hle
        exact le_antisymm hle (solver.valid _).radius_nonneg
      have h2ερ_lt : 2 * (ε / 2) * scaleRadius dmin iStar.1 < dmin := by
        have hEq : 2 * (ε / 2) * scaleRadius dmin iStar.1 = rExp := by
          dsimp only [rExp]
          rw [hrsol_zero]
          ring
        linarith [hsp.dmin_pos]
      have hsol_S_zero : IsValidKCenterSolution k z (ms iStar).allPoints sol.1 0 := by
        have hv : IsValidKCenterSolution k z (ms iStar).allPoints sol.1 sol.2 :=
          solver.valid (ms iStar).allPoints
        rwa [hrsol_zero] at hv
      refine ⟨cover_zero_of_tau_le (hinv iStar) hsp h2ερ_lt htau_le hsol_S_zero, ?_⟩
      rw [hopt_zero, mul_zero]
    · push Not at hr_small
      have hopt_pos : 0 < optRadius k z P := by
        by_contra hle0
        push Not at hle0
        have hopt0 : optRadius k z P = 0 := le_antisymm hle0 (optRadius_nonneg _ _ _)
        -- At `i = 0`, `tau ≤ t` must hold (else `opt > dmin > 0`), so `iStar = 0`.
        have hp0 : p 0 = true := by
          have h0_lt : 0 < numScales dmin dmax := by have := two_le_numScales dmin dmax; omega
          simp only [p, h0_lt, ↓reduceDIte, decide_eq_true_eq]
          by_contra hlt
          push Not at hlt
          have hgt := (hinv ⟨0, h0_lt⟩).inv1 t le_rfl hlt
          have hpos0 := scaleRadius_pos hsp.dmin_pos 0
          linarith
        have hiStar0 : iStar.1 = 0 := by simp [iStar, idxAndSteps, hp0]
        have hrsol0 : sol.2 = 0 := by
          have hle := hsol_approx
          rw [hopt0, mul_zero] at hle
          exact le_antisymm hle (solver.valid _).radius_nonneg
        have hr_eq : rExp = ε * (dmin / 2) := by simp [rExp, hrsol0, hiStar0, scaleRadius_zero]
        nlinarith [hsp.dmin_pos]
      have hopt_ge_half : dmin / 2 ≤ optRadius k z P :=
        (optRadius_eq_zero_or_ge_half_dmin hk hsp hP_sub).resolve_left hopt_pos.ne'
      have hρ_le_opt : scaleRadius dmin iStar.1 ≤ optRadius k z P := by
        rcases hidx_spec.2.2.1 with hi0 | hprev_f
        · change scaleRadius dmin idxAndSteps.1 ≤ optRadius k z P
          rw [hi0, scaleRadius_zero]
          exact hopt_ge_half
        · have hprev_lt : idxAndSteps.1 - 1 < numScales dmin dmax := by omega
          have htau_gt : t < (ms ⟨idxAndSteps.1 - 1, hprev_lt⟩).tau := by
            simp only [p, hprev_lt, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hprev_f
            exact hprev_f
          have hgt := (hinv ⟨idxAndSteps.1 - 1, hprev_lt⟩).inv1 t le_rfl htau_gt
          have hi_pos : 0 < idxAndSteps.1 := by
            by_contra h0
            have h0eq : idxAndSteps.1 = 0 := by omega
            have := hidx_spec.2.1
            rw [h0eq] at this hprev_f
            simp at hprev_f
            exact absurd (hprev_f.symm.trans this) (by decide)
          have hdouble : 2 * scaleRadius dmin (idxAndSteps.1 - 1) = scaleRadius dmin iStar.1 := by
            have hsucc : (idxAndSteps.1 - 1) + 1 = idxAndSteps.1 := Nat.sub_add_cancel hi_pos
            change 2 * scaleRadius dmin (idxAndSteps.1 - 1) = scaleRadius dmin idxAndSteps.1
            rw [← scaleRadius_succ, hsucc]
          linarith
      refine ⟨hsol_exp, ?_⟩
      have hc1 : 1 ≤ c := solver.c_ge_one
      have hopt_nn : 0 ≤ optRadius k z P := optRadius_nonneg _ _ _
      calc rExp = sol.2 + ε * scaleRadius dmin iStar.1 := rfl
        _ ≤ c * optRadius k z P + ε * optRadius k z P := by nlinarith
        _ ≤ (1 + ε) * c * optRadius k z P := by
          have hnn : 0 ≤ ε * (c - 1) * optRadius k z P :=
            mul_nonneg (mul_nonneg hε0.le (by linarith)) hopt_nn
          linarith
  have hst_iStar : ((ms iStar).storage : ℝ) ≤ M := hper iStar
  have hst_floor : (ms iStar).storage ≤ Nat.floor M := Nat.le_floor hst_iStar
  dsimp only
  rw [hout_eq]
  exact ⟨h1, h2, h3, h4_valid_approx.1, h4_valid_approx.2, hst_iStar,
    hT_mono hst_floor, hidx_spec.2.2.2⟩

end Papers.arxiv_2109_11853

