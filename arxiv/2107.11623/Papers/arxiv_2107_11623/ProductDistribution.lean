/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Goud Boddu, Rahul Jain, Han-Hsuan
   Lin, "On relating one-way classical and quantum communication complexities",
   arXiv:2107.11623, https://arxiv.org/abs/2107.11623, DOI:
   https://doi.org/10.22331/q-2023-05-22-1010. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11623.Preliminaries
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Product-Distribution Relation Between One-Way Classical and Quantum Complexities

This module formalizes Section 3 and Theorem 1 of
Boddu, Jain, and Lin (`arXiv:2107.11623`):

For any partial function `f : X × Y → Z ∪ {⊥}` with `d = |Z| ≥ 2`, product distribution
`μ = μ_X ⊗ μ_Y` supported on `f⁻¹(Z)`, `0 ≤ ε ≤ 1 - 1/d`, and `η > 0`:
1. `R^{1,μ}_{2ε - dε²/(d-1) + η}(f) ≤ 2 Q^{1,μ,*}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`,
2. `R^{1,μ}_{2ε - dε²/(d-1) + η}(f) ≤ Q^{1,μ}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`,
3. `R^{1,μ_X}_{2ε - dε²/(d-1) + η}(f) ≤ 2 Q^{1,μ_X,*}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`,
4. `R^{1,μ_X}_{2ε - dε²/(d-1) + η}(f) ≤ Q^{1,μ_X}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`,

together with a concrete non-degenerate non-vacuity witness.

All results are proved from first principles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_11623

open Matrix Finset Cslib Cslib.Quantum Cslib.Probability
open PaperLib.Quantum PaperLib.Communication
open scoped MatrixOrder ComplexOrder Kronecker Cslib.Probability.PMF

/-! ### Core PGM-splitting + JRS-compression conversion for an ensemble of quantum states -/

section CoreConversion

/-- Given any quantum state family `ρ : X → Matrix Q Q ℂ` whose cq-state satisfies
`cqState μX ρ ≤ 2^k • (ρ_X ⊗ σ_Q)` for a density matrix `σ_Q`, Alice measuring with `pgmPOVM μX ρ`
and compressing via JRS rejection sampling yields a `(k + jrsExtraBits η)`-bit public-coin
classical one-way protocol whose pointwise success probability on every `y` (for which `f · y` is
defined on `μX.support`) is at least `renesPgmBound |Z| (optGuessingProb_y) - η`. -/
private theorem pgm_jrs_conversion {X Y Z Q : Type*} [Fintype X] [DecidableEq X] [Finite Y]
    [Fintype Z] [Nonempty Z] [Fintype Q] [DecidableEq Q]
    (f : X → Y → Option Z) (μX : PMF X) (ρ : X → Matrix Q Q ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (bob : Y → POVM Z Q) (k : ℕ) {η : ℝ} (hη : 0 < η)
    (hdom : ∃ σ : Matrix Q Q ℂ, IsDensityMatrix σ ∧
      cqState μX ρ ≤ (2 : ℝ) ^ k • (partialTraceRight (cqState μX ρ) ⊗ₖ σ)) :
    ∃ P : PublicCoinOneWay X Y Z,
      P.commCost ≤ ((k + jrsExtraBits η : ℕ) : ℕ∞) ∧
      ∀ y : Y, (∀ x ∈ μX.support, (f x y).isSome) →
        ∑ x : X, (μX x).toReal * P.pointError f x y ≤
          (1 - renesPgmBound (Fintype.card Z)
            (∑ x : X, (μX x).toReal *
              match f x y with
              | none => 0
              | some z => (bob y).densityProb (ρ x) z)) + η := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  -- Step 1: Alice's PGM measurement `M_X = pgmPOVM μX ρ` induces the classical channel `cond`.
  let M_X : POVM X Q := PaperLib.Quantum.pgmPOVM μX ρ hρ
  let cond : X → PMF X := fun x ↦ M_X.measureDensity (ρ x) (hρ x)
  obtain ⟨σQ, hσQ, hcq_le⟩ := hdom
  let σC : PMF X := M_X.measureDensity σQ hσQ
  -- Step 2: Data processing for domination: `cond x c ≤ 2^k * σC c` for all `x ∈ μX.support`.
  have hcond_dom : ∀ x ∈ μX.support, ∀ c : X,
      (cond x c).toReal ≤ (2 : ℝ) ^ k * (σC c).toReal := by
    intro x hx c
    have hpx_pos : 0 < (μX x).toReal := ENNReal.toReal_pos hx (μX.apply_ne_top x)
    have hsingle : (Matrix.single x x (1 : ℂ)).PosSemidef := by
      have h1 : Matrix.single x x (1 : ℂ) = (Matrix.single x x 1)ᴴ * Matrix.single x x 1 := by
        rw [conjTranspose_single, star_one, single_mul_single_same, one_mul]
      rw [h1]
      exact posSemidef_conjTranspose_mul_self _
    have hE_psd : (Matrix.single x x (1 : ℂ) ⊗ₖ M_X.effect c).PosSemidef :=
      hsingle.kronecker (M_X.posSemidef c)
    have hdiff_psd : ((2 : ℝ) ^ k • (partialTraceRight (cqState μX ρ) ⊗ₖ σQ) -
        cqState μX ρ).PosSemidef := Matrix.le_iff.mp hcq_le
    have htr := (Complex.nonneg_iff.mp (hE_psd.trace_mul_nonneg hdiff_psd)).1
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at htr
    have htr_cq :
        ((Matrix.single x x (1 : ℂ) ⊗ₖ M_X.effect c) * cqState μX ρ).trace.re =
          (μX x).toReal * (cond x c).toReal := by
      have htr_c : ((Matrix.single x x (1 : ℂ) ⊗ₖ M_X.effect c) * cqState μX ρ).trace =
          ((μX x).toReal : ℂ) * (M_X.effect c * ρ x).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Matrix.single_apply, PaperLib.Quantum.cqState_apply, Fintype.sum_prod_type,
          Finset.mul_sum]
        rw [Finset.sum_eq_single x]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single x]
          · simp only [ite_true, and_self, one_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (mem_univ _) h
        · intro x' _ hx'
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [hx'.symm]
        · intro h; exact absurd (mem_univ _) h
      rw [htr_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [show (cond x c).toReal = (M_X.effect c * ρ x).trace.re from by
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (M_X.densityProb_nonneg (hρ x).posSemidef c), POVM.densityProb]]
    have htr_prod :
        ((Matrix.single x x (1 : ℂ) ⊗ₖ M_X.effect c) *
          ((2 : ℝ) ^ k • (partialTraceRight (cqState μX ρ) ⊗ₖ σQ))).trace.re =
          (2 : ℝ) ^ k * ((μX x).toReal * (σC c).toReal) := by
      rw [PaperLib.Quantum.partialTraceRight_cqState μX hρ, Matrix.mul_smul, trace_smul,
        ← mul_kronecker_mul, trace_kronecker, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hdiag :
          (Matrix.single x x (1 : ℂ) * diagonal (fun x' : X ↦ ((μX x').toReal : ℂ))).trace =
            ((μX x).toReal : ℂ) := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
          Matrix.diagonal_apply]
      rw [hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [show (σC c).toReal = (M_X.effect c * σQ).trace.re from by
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (M_X.densityProb_nonneg hσQ.posSemidef c), POVM.densityProb]]
    rw [htr_cq, htr_prod] at htr
    have hmul : (μX x).toReal * (cond x c).toReal ≤
      (μX x).toReal * ((2 : ℝ) ^ k * (σC c).toReal) := by
      linarith
    exact le_of_mul_le_mul_left hmul hpx_pos
  -- Step 3: JRS message compression of `cond` into `(k + jrsExtraBits η)` bits.
  set m := jrsExtraBits η
  set N := 2 ^ (k + m)
  obtain ⟨alice, dec, hsim⟩ :=
    jrs_rejection_sampling_simulation cond σC μX.support k hη hcond_dom
  let zDefault : Z := Classical.arbitrary Z
  let bobDec : (Fin N → X) → Y → BitString (k + m) → PMF Z :=
    fun r y msg ↦ PMF.pure ((f (dec r msg) y).getD zDefault)
  let P : PublicCoinOneWay X Y Z :=
    PublicCoinOneWay.ofPublicPrivate (k + m) (PMF.pi (fun _ : Fin N ↦ σC)) alice bobDec
  refine ⟨P, PublicCoinOneWay.commCost_ofPublicPrivate_le _ _ _ _, fun y hfy ↦ ?_⟩
  -- Step 4: Bound `distError` on fixed `y` using PGM optimality + splitting + TV bound!
  by_cases hd : 2 ≤ Fintype.card Z
  · -- Define pushed-forward ensemble `(μy, ρy)` on `Z` for this fixed `y`.
    let fy : X → Z := fun x ↦ (f x y).getD zDefault
    have hfy_eq (x : X) (hx : x ∈ μX.support) : f x y = some (fy x) := by
      have hs := hfy x hx
      cases h : f x y with
      | none => simp [h] at hs
      | some z => simp [fy, h]
    let μy : PMF Z := μX.map fy
    let ρy : Z → Matrix Q Q ℂ := fun z ↦
      if hz : z ∈ μy.support then
        ((μy z).toReal)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x ↦ fy x = z), (μX x).toReal • ρ x
      else
        ρ μX.support_nonempty.choose
    have hρy : ∀ z, IsDensityMatrix (ρy z) := by
      intro z
      dsimp only [ρy]
      split_ifs with hz
      · have hz_pos : 0 < (μy z).toReal := ENNReal.toReal_pos hz (μy.apply_ne_top z)
        refine ⟨(posSemidef_sum _ fun x _ ↦ (hρ x).posSemidef.smul ENNReal.toReal_nonneg).smul
          (inv_nonneg.mpr hz_pos.le), ?_⟩
        rw [trace_smul, trace_sum]
        simp_rw [trace_smul, (hρ _).trace_eq_one, Complex.real_smul, mul_one]
        have hpmap : ((μy z).toReal : ℂ) =
            ∑ x ∈ Finset.univ.filter (fun x ↦ fy x = z), ((μX x).toReal : ℂ) := by
          have hr : (μy z).toReal = ∑ x ∈ Finset.univ.filter (fun x ↦ fy x = z), (μX x).toReal := by
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases h : z = fy x <;> simp [h, eq_comm]
          exact_mod_cast hr
        rw [← hpmap, ← Complex.ofReal_mul, inv_mul_cancel₀ hz_pos.ne', Complex.ofReal_one]
      · exact hρ _
    have hfiber (z : Z) :
        (μy z).toReal • ρy z =
          ∑ x ∈ Finset.univ.filter (fun x ↦ fy x = z), (μX x).toReal • ρ x := by
      dsimp only [ρy]
      split_ifs with hz
      · have hz_pos : 0 < (μy z).toReal := ENNReal.toReal_pos hz (μy.apply_ne_top z)
        rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      · have hz0 : (μy z).toReal = 0 := by rw [(μy.apply_eq_zero_iff z).mpr hz, ENNReal.toReal_zero]
        rw [hz0, zero_smul]
        symm
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hfx : fy x = z := (mem_filter.mp hx).2
        have hx0 : x ∉ μX.support := by
          intro hxm
          apply hz
          rw [PMF.mem_support_map_iff]
          exact ⟨x, hxm, hfx⟩
        rw [(μX.apply_eq_zero_iff x).mpr hx0, ENNReal.toReal_zero, zero_smul]
    -- Apply Renes PGM optimality to `(μy, ρy)` and Bob's POVM `bob y`!
    have hpgm_opt := PaperLib.Quantum.pgm_guessingProb_ge_renesPgmBound hd μy hρy (bob y)
    -- Match `guessingProb μy ρy (bob y)` with Bob's average success probability on `y`.
    have hbob_eq : guessingProb μy ρy (bob y) =
        ∑ x : X, (μX x).toReal *
          match f x y with
          | none => 0
          | some z => (bob y).densityProb (ρ x) z := by
      refine (PaperLib.Quantum.guessingProb_eq_sum_trace_re μy ρy (bob y)).trans ?_
      simp_rw [hfiber, Matrix.mul_sum, trace_sum, Complex.re_sum]
      have h2 (x : X) (z : Z) :
          ((bob y).effect z * ((μX x).toReal • ρ x)).trace.re =
            (μX x).toReal * (bob y).densityProb (ρ x) z := by
        rw [POVM.densityProb, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [h2]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fy) (fun _ _ ↦ mem_univ _)]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hxm : x ∈ μX.support
      · rw [hfy_eq x hxm, (mem_filter.mp hx).2]
      · simp [(μX.apply_eq_zero_iff x).mpr hxm]
    -- Match `pgmGuessingProb μy ρy hρy` with the success probability of the intermediate protocol
    -- where Alice sends `C ~ cond x` and Bob outputs `fy C`!
    have hsplit_eq : pgmGuessingProb μy ρy hρy =
        ∑ x : X, (μX x).toReal * ((cond x).toOuterMeasure {c | fy c = fy x}).toReal := by
      refine (PaperLib.Quantum.pgmGuessingProb_eq_sum_trace_re μy ρy hρy).trans ?_
      have hsplit_z (z : Z) : (PaperLib.Quantum.pgmPOVM μy ρy hρy).effect z =
          ∑ c ∈ Finset.univ.filter (fun c ↦ fy c =
            z), (PaperLib.Quantum.pgmPOVM μX ρ hρ).effect c :=
        (PaperLib.Quantum.pgmPOVM_effect_sum_fiber μX hρ fy ρy hρy hfiber z).symm
      simp_rw [hfiber, hsplit_z, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Complex.re_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fy) (fun _ _ ↦ mem_univ _)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      -- Swap sum over `x` (with `fy x = z`) and `c` (with `fy c = z`).
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfx : fy x = z := (mem_filter.mp hx).2
      rw [hfx, PMF.toOuterMeasure_apply_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ by
          simp only [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
      have hind : ∑ c : X, ({c | fy c = z}.indicator (⇑(cond x)) c).toReal =
          ∑ c ∈ Finset.univ.filter (fun c ↦ fy c = z), (cond x c).toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      rw [hind, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, show (cond x c).toReal =
          ((PaperLib.Quantum.pgmPOVM μX ρ hρ).effect c * ρ x).trace.re from by
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal
            ((PaperLib.Quantum.pgmPOVM μX ρ hρ).densityProb_nonneg (hρ x).posSemidef c),
          POVM.densityProb]]
    -- Now compare `P.pointError f x y` with `1 - ((cond x).toOuterMeasure {c | fy c = fy
    -- x}).toReal`
    -- via `abs_sum_mul_sub_le` using `dist (cond x) (sim x) ≤ η`!
    have hpt_bound (x : X) (hx : x ∈ μX.support) :
        P.pointError f x y ≤
          (1 - ((cond x).toOuterMeasure {c | fy c = fy x}).toReal) + η := by
      rw [PublicCoinOneWay.pointError_eq_one_sub_outputPMF, hfy_eq x hx,
        PublicCoinOneWay.outputPMF_ofPublicPrivate]
      dsimp only
      set sim := (PMF.pi (fun _ : Fin N ↦ σC)).bind fun r ↦ (alice r x).map (dec r)
      have hout : ((PMF.pi (fun _ : Fin N ↦ σC)).bind fun r ↦
          (alice r x).bind fun msg ↦ bobDec r y msg) (fy x) =
          (sim.map fun c ↦ fy c) (fy x) := by
        simp only [sim, bobDec, fy, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rfl
      rw [hout]
      have hmap_toReal (p : PMF X) :
          ((p.map fy) (fy x)).toReal = (p.toOuterMeasure {c | fy c = fy x}).toReal := by
        rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply_fintype]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases h : fy c = fy x
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hmap_toReal sim]
      have hdiff :
          |(∑ c : X, (cond x c).toReal * (if fy c = fy x then (1 : ℝ) else 0)) -
            (∑ c : X, (sim c).toReal * (if fy c = fy x then (1 : ℝ) else 0))| ≤
          dist (cond x) sim := by
        -- Indicator `{c | fy c = fy x}` has values in `[0, 1]`, so shifting by `-1/2` gives `|·| ≤
        -- 1/2`!
        let sc (c : X) : ℝ := (if fy c = fy x then (1 : ℝ) else 0) - 1 / 2
        have hsc : ∀ c, |sc c| ≤ 1 / 2 := fun c ↦ by dsimp only [sc]; split_ifs <;> norm_num
        have h := Cslib.Probability.PMF.abs_sum_mul_sub_le (cond x) sim sc hsc
        have heq1 : ∑ c : X, (cond x c).toReal * sc c =
            (∑ c : X, (cond x c).toReal * (if fy c = fy x then (1 : ℝ) else 0)) - 1 / 2 := by
          simp only [sc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
        have heq2 : ∑ c : X, (sim c).toReal * sc c =
            (∑ c : X, (sim c).toReal * (if fy c = fy x then (1 : ℝ) else 0)) - 1 / 2 := by
          simp only [sc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [heq1, heq2] at h
        have hcancel :
            ((∑ c : X, (cond x c).toReal * (if fy c = fy x then 1 else 0)) - 1 / 2) -
            ((∑ c : X, (sim c).toReal * (if fy c = fy x then 1 else 0)) - 1 / 2) =
            (∑ c : X, (cond x c).toReal * (if fy c = fy x then 1 else 0)) -
            (∑ c : X, (sim c).toReal * (if fy c = fy x then 1 else 0)) := by ring
        rw [hcancel] at h
        linarith
      have hmeas_eq (p : PMF X) :
          (p.toOuterMeasure {c | fy c = fy x}).toReal =
            ∑ c : X, (p c).toReal * (if fy c = fy x then (1 : ℝ) else 0) := by
        rw [PMF.toOuterMeasure_apply_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ by
            simp only [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun c _ ↦ by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
      rw [hmeas_eq (cond x), hmeas_eq sim]
      have hsim_le := hsim x hx
      linarith [(le_abs_self _).trans hdiff]
    calc
      ∑ x : X, (μX x).toReal * P.pointError f x y
          ≤ ∑ x : X, (μX x).toReal *
              ((1 - ((cond x).toOuterMeasure {c | fy c = fy x}).toReal) + η) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx : x ∈ μX.support
        · exact mul_le_mul_of_nonneg_left (hpt_bound x hx) ENNReal.toReal_nonneg
        · simp [(μX.apply_eq_zero_iff x).mpr hx]
      _ = (1 - pgmGuessingProb μy ρy hρy) + η := by
        rw [hsplit_eq]
        simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ (1 - renesPgmBound (Fintype.card Z) (guessingProb μy ρy (bob y))) + η := by linarith
      _ = _ := by rw [hbob_eq]
  · -- Degenerate case `Fintype.card Z = 1`: `P.pointError` is identically `0`!
    have hsub : Subsingleton Z := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h0 (x : X) : P.pointError f x y = 0 := by
      rw [PublicCoinOneWay.pointError_eq_one_sub_outputPMF]
      cases f x y with
      | none => rfl
      | some z =>
        dsimp only
        have h1 : P.outputPMF x y z = 1 := by
          have hs := (P.outputPMF x y).tsum_coe
          rw [tsum_eq_single z (fun z' hz' ↦ absurd (Subsingleton.elim z' z) hz')] at hs
          exact hs
        rw [h1, ENNReal.toReal_one, sub_self]
    simp_rw [h0, mul_zero, Finset.sum_const_zero]
    -- And the RHS is nonnegative since `g(p) ≤ 1` for `d = 1`? Wait: for `d = 1`, `g` divides by
    -- `0`!
    -- For `d = 1`, `renesPgmBound 1 x = x^2 + 0 = x^2 ≤ 1` since `0 ≤ x ≤ 1`!
    have hd1 : Fintype.card Z = 1 := le_antisymm (by omega) Fintype.card_pos
    have hx_le : ∑ x : X, (μX x).toReal *
        (match f x y with | none => 0 | some z => (bob y).densityProb (ρ x) z) ≤ 1 := by
      calc
        _ ≤ ∑ x : X, (μX x).toReal * 1 := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          cases f x y with
          | none => norm_num
          | some z =>
            calc (bob y).densityProb (ρ x) z
                ≤ ∑ z' : Z, (bob y).densityProb (ρ x) z' :=
                  Finset.single_le_sum (fun z' _ ↦ (bob y).densityProb_nonneg (hρ x).posSemidef z')
                    (mem_univ z)
              _ = 1 := by rw [(bob y).sum_densityProb, (hρ x).trace_eq_one, Complex.one_re]
        _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
    have hx_nn : 0 ≤ ∑ x : X, (μX x).toReal *
        (match f x y with | none => 0 | some z => (bob y).densityProb (ρ x) z) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
        cases f x y with
        | none => exact le_rfl
        | some z => exact (bob y).densityProb_nonneg (hρ x).posSemidef z)
    have hr1 : renesPgmBound (Fintype.card Z)
        (∑ x : X, (μX x).toReal *
          match f x y with | none => 0 | some z => (bob y).densityProb (ρ x) z) =
        (∑ x : X, (μX x).toReal *
          match f x y with | none => 0 | some z => (bob y).densityProb (ρ x) z) ^ 2 := by
      rw [hd1]
      exact PaperLib.Quantum.renesPgmBound_one _
    rw [hr1]
    nlinarith

end CoreConversion

/-! ### Theorem 1: Four Product-Distribution Inequalities -/

section Theorem1

/-- Exact `2^(2 * msgQubits)` domination witness for an entanglement-assisted protocol's
classical–quantum state `ρ_{X, D, B}` (from Fact 5's product-marginal bound). -/
private theorem entangled_bobState_domination {X Y Z : Type*} [Finite X] [DecidableEq X] [Fintype Z]
    (PQ : EntangledQuantumOneWay X Y Z) (μX : PMF X) :
    ∃ σ : Matrix (BitString PQ.msgQubits × Fin PQ.bobAncDim)
      (BitString PQ.msgQubits × Fin PQ.bobAncDim) ℂ, IsDensityMatrix σ ∧
      cqState μX PQ.bobState ≤ (2 : ℝ) ^ (2 * PQ.msgQubits) •
        (partialTraceRight (cqState μX PQ.bobState) ⊗ₖ σ) := by
  have : Fintype X := Fintype.ofFinite X
  let swapDB := Equiv.prodComm (BitString PQ.msgQubits) (Fin PQ.bobAncDim)
  let ρBD := fun x ↦ reindex swapDB swapDB (PQ.bobState x)
  have hρBD : ∀ x, IsDensityMatrix (ρBD x) := fun x ↦ by
    refine ⟨(PQ.bobState_isDensityMatrix x).posSemidef.submatrix swapDB.symm, ?_⟩
    simpa [ρBD, trace, diag_apply, reindex_apply, submatrix_apply] using
      (swapDB.symm.sum_comp _).trans (PQ.bobState_isDensityMatrix x).trace_eq_one
  have hcq_BD := PaperLib.Quantum.isDensityMatrix_cqState μX hρBD
  let e := (Equiv.prodAssoc X (Fin PQ.bobAncDim) (BitString PQ.msgQubits)).symm
  let ρ' := reindex e e (cqState μX ρBD)
  have hρ'_psd : ρ'.PosSemidef := hcq_BD.posSemidef.submatrix e.symm
  have hposD : (0 : ℝ) < (Fintype.card (BitString PQ.msgQubits) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let uD : Matrix (BitString PQ.msgQubits) (BitString PQ.msgQubits) ℂ :=
    ((Fintype.card (BitString PQ.msgQubits) : ℝ)⁻¹) • 1
  have huD : IsDensityMatrix uD := by
    refine ⟨PosSemidef.one.smul (inv_nonneg.mpr hposD.le), ?_⟩
    rw [trace_smul, trace_one, Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ hposD.ne'
  have hρB : IsDensityMatrix (partialTraceLeft (pureState PQ.sharedState)) :=
    (isDensityMatrix_pureState PQ.sharedState_norm).partialTraceLeft
  let σDB : Matrix (BitString PQ.msgQubits × Fin PQ.bobAncDim)
      (BitString PQ.msgQubits × Fin PQ.bobAncDim) ℂ :=
    uD ⊗ₖ partialTraceLeft (pureState PQ.sharedState)
  have hσDB : IsDensityMatrix σDB := ⟨huD.posSemidef.kronecker hρB.posSemidef, by
    rw [trace_kronecker, huD.trace_eq_one, hρB.trace_eq_one, mul_one]⟩
  refine ⟨σDB, hσDB, ?_⟩
  have hle' :=
    PaperLib.Quantum.posSemidef_le_card_right_smul_partialTraceRight_kronecker_one hρ'_psd
  have hcardD : (Fintype.card (BitString PQ.msgQubits) : ℝ) = (2 : ℝ) ^ PQ.msgQubits := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpt_eq : partialTraceRight ρ' =
      partialTraceRight (cqState μX PQ.bobState) ⊗ₖ
        partialTraceLeft (pureState PQ.sharedState) := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    rw [PaperLib.Quantum.partialTraceRight_cqState μX PQ.bobState_isDensityMatrix]
    simp only [ρ', e, partialTraceRight_apply, reindex_apply, submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, PaperLib.Quantum.cqState_apply,
      kroneckerMap_apply, diagonal_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [ite_true, ← Finset.mul_sum]
      congr 1
      have h1 := congrFun (congrFun (PQ.partialTraceLeft_bobState x₁) b₁) b₂
      simpa [ρBD, swapDB, partialTraceLeft_apply] using h1
    · simp [hx]
  let E : X × (BitString PQ.msgQubits × Fin PQ.bobAncDim) ≃
      (X × Fin PQ.bobAncDim) × BitString PQ.msgQubits :=
    { toFun := fun p ↦ ((p.1, p.2.2), p.2.1)
      invFun := fun q ↦ (q.1.1, (q.2, q.1.2))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hsub := (Matrix.le_iff.mp hle').submatrix E
  rw [Matrix.le_iff]
  convert hsub using 1
  ext ⟨x₁, d₁, b₁⟩ ⟨x₂, d₂, b₂⟩
  rw [hpt_eq]
  simp only [ρ', e, E, σDB, uD, submatrix_apply, reindex_apply, Matrix.sub_apply,
    Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, hcardD,
    PaperLib.Quantum.cqState_apply, ρBD, swapDB, Equiv.coe_fn_mk, Equiv.symm_symm,
    Equiv.prodAssoc_apply, Equiv.prodComm_symm, Equiv.prodComm_apply]
  by_cases hd_eq : d₁ = d₂
  · subst hd_eq
    simp only [ite_true, Complex.real_smul, mul_one, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hpow : (2 : ℂ) ^ (2 * PQ.msgQubits) * ((2 : ℂ) ^ PQ.msgQubits)⁻¹ =
        (2 : ℂ) ^ PQ.msgQubits := by
      rw [two_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
    have hsc : (2 : ℂ) ^ (2 * PQ.msgQubits) *
        (partialTraceRight (cqState μX PQ.bobState) x₁ x₂ *
          (((2 : ℂ) ^ PQ.msgQubits)⁻¹ * partialTraceLeft (pureState PQ.sharedState) b₁ b₂)) =
        (2 : ℂ) ^ PQ.msgQubits *
          (partialTraceRight (cqState μX PQ.bobState) x₁ x₂ *
            partialTraceLeft (pureState PQ.sharedState) b₁ b₂) := by
      calc
        _ = ((2 : ℂ) ^ (2 * PQ.msgQubits) * ((2 : ℂ) ^ PQ.msgQubits)⁻¹) *
            (partialTraceRight (cqState μX PQ.bobState) x₁ x₂ *
              partialTraceLeft (pureState PQ.sharedState) b₁ b₂) := by ring
        _ = _ := by rw [hpow]
    rw [hsc]
    rfl
  · simp [hd_eq]

/-- Exact `2^msgQubits` domination witness for an unassisted quantum one-way protocol's
classical–quantum state `ρ_{X, D}` (from Fact 1). -/
private theorem unassisted_alice_domination {X Y Z : Type*} [Finite X] [DecidableEq X] [Fintype Z]
    (PQ : QuantumOneWay X Y Z) (μX : PMF X) :
    ∃ σ : Matrix (BitString PQ.msgQubits) (BitString PQ.msgQubits) ℂ, IsDensityMatrix σ ∧
      cqState μX PQ.alice ≤ (2 : ℝ) ^ PQ.msgQubits •
        (partialTraceRight (cqState μX PQ.alice) ⊗ₖ σ) := by
  have : Fintype X := Fintype.ofFinite X
  have hposD : (0 : ℝ) < (Fintype.card (BitString PQ.msgQubits) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let uD : Matrix (BitString PQ.msgQubits) (BitString PQ.msgQubits) ℂ :=
    ((Fintype.card (BitString PQ.msgQubits) : ℝ)⁻¹) • 1
  have huD : IsDensityMatrix uD := ⟨PosSemidef.one.smul (inv_nonneg.mpr hposD.le), by
    rw [trace_smul, trace_one, Complex.real_smul]; exact_mod_cast inv_mul_cancel₀ hposD.ne'⟩
  refine ⟨uD, huD, ?_⟩
  have hcardD : (Fintype.card (BitString PQ.msgQubits) : ℝ) = (2 : ℝ) ^ PQ.msgQubits := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hcardD]
  have hsm : (Fintype.card (BitString PQ.msgQubits) : ℝ) •
      (partialTraceRight (cqState μX PQ.alice) ⊗ₖ uD) =
      partialTraceRight (cqState μX PQ.alice) ⊗ₖ 1 := by
    simp only [uD, kronecker_smul, smul_smul, mul_inv_cancel₀ hposD.ne', one_smul]
  rw [hsm]
  exact PaperLib.Quantum.cqState_le_kronecker_one μX PQ.alice_density

/-- **Theorem 1 (Inequality 1)**: Entanglement-assisted product distribution:
`R^{1,μ}_{2ε - dε²/(d-1) + η}(f) ≤ 2 Q^{1,μ,*}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`. -/
public theorem theorem1_entangled_product {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty Z] (f : X → Y → Option Z)
    (μX : PMF X) (μY : PMF Y) (hd : 2 ≤ Fintype.card Z) {ε η : ℝ}
    (hε1 : ε ≤ 1 - 1 / (Fintype.card Z : ℝ)) (hη : 0 < η)
    (hsupp : ∀ x ∈ μX.support, ∀ y ∈ μY.support, (f x y).isSome) :
    let μ := μX.bind (fun x ↦ μY.map (fun y ↦ (x, y)))
    R1_dist (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) + η) f μ ≤
      2 * Q1_star_dist ε f μ + (jrsExtraBits η : ℕ∞) := by
  classical
  intro μ
  cases hQ : Q1_star_dist ε f μ using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by norm_num : (2 : ℕ∞) ≠ 0), top_add]
    exact le_top
  | coe a =>
    -- Extract a protocol `P_Q` with `msgQubits ≤ a` and `distError f μ ≤ ε`.
    obtain ⟨PQ, hPQ_err, hPQ_cost⟩ :=
      PaperLib.Communication.exists_entangledQuantumOneWay_of_distComplexity_le hQ.le
    have hdom := entangled_bobState_domination PQ μX
    -- Apply `pgm_jrs_conversion`!
    obtain ⟨PC, hPC_cost, hPC_err⟩ :=
      pgm_jrs_conversion f μX PQ.bobState PQ.bobState_isDensityMatrix PQ.bob
        (2 * PQ.msgQubits) hη hdom
    -- Average over `y ← μY` and apply convexity (Jensen's inequality) of `renesPgmBound`!
    have hPC_dist : PC.distError f μ ≤
        (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1)) + η := by
      rw [PC.distError_product f μX μY]
      let succY (y : Y) : ℝ :=
        ∑ x : X, (μX x).toReal *
          match f x y with
          | none => 0
          | some z => (PQ.bob y).densityProb (PQ.bobState x) z
      have havg_succ : 1 - ε ≤ ∑ y : Y, (μY y).toReal * succY y := by
        have hq_eq : PQ.distError f μ = ∑ y : Y, (μY y).toReal * (1 - succY y) := by
          rw [PQ.distError_product f μX μY]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : y ∈ μY.support
          · congr 1
            have hsum1 : ∑ x : X, (μX x).toReal = 1 := Cslib.Probability.PMF.sum_toReal μX
            rw [← hsum1, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ μX.support
            · have hs := hsupp x hx y hy
              cases hf : f x y with
              | none => simp [hf] at hs
              | some z => rw [PQ.pointError_some hf]; ring
            · simp [(μX.apply_eq_zero_iff x).mpr hx]
          · simp [(μY.apply_eq_zero_iff y).mpr hy]
        have hsum1 : ∑ y : Y, (μY y).toReal = 1 := Cslib.Probability.PMF.sum_toReal μY
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1] at hq_eq
        linarith
      -- Apply convexity + monotonicity of `renesPgmBound`!
      have hjensen :
          renesPgmBound (Fintype.card Z) (1 - ε) ≤
            ∑ y : Y, (μY y).toReal * renesPgmBound (Fintype.card Z) (succY y) := by
        calc
          renesPgmBound (Fintype.card Z) (1 - ε)
              ≤ renesPgmBound (Fintype.card Z) (∑ y : Y, (μY y).toReal * succY y) :=
            renesPgmBound_mono hd (by linarith) havg_succ
          _ ≤ ∑ y : Y, (μY y).toReal * renesPgmBound (Fintype.card Z) (succY y) := by
            simpa only [smul_eq_mul] using
              (renesPgmBound_convexOn hd).map_sum_le (t := Finset.univ)
                (w := fun y ↦ (μY y).toReal) (p := succY)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal μY)
                (fun _ _ ↦ Set.mem_univ _)
      calc
        ∑ y : Y, (μY y).toReal * ∑ x : X, (μX x).toReal * PC.pointError f x y
            ≤ ∑ y : Y, (μY y).toReal *
                ((1 - renesPgmBound (Fintype.card Z) (succY y)) + η) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : y ∈ μY.support
          · exact mul_le_mul_of_nonneg_left (hPC_err y (fun x hx ↦ hsupp x hx y hy))
              ENNReal.toReal_nonneg
          · simp [(μY.apply_eq_zero_iff y).mpr hy]
        _ = (1 - ∑ y : Y, (μY y).toReal * renesPgmBound (Fintype.card Z) (succY y)) + η := by
          simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ (1 - renesPgmBound (Fintype.card Z) (1 - ε)) + η := by linarith
        _ = _ := by rw [renesPgmBound_one_sub hd]; ring
    have hR1 : R1_dist (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) + η) f μ ≤
        PC.commCost := enat_iInf_subtype_le hPC_dist
    have hcost : ((2 * PQ.msgQubits + jrsExtraBits η : ℕ) : ℕ∞) ≤
        2 * (a : ℕ∞) + (jrsExtraBits η : ℕ∞) := by
      exact_mod_cast (show 2 * PQ.msgQubits + jrsExtraBits η ≤ 2 * a + jrsExtraBits η by omega)
    exact hR1.trans (hPC_cost.trans hcost)

/-- **Theorem 1 (Inequality 2)**: Unassisted product distribution:
`R^{1,μ}_{2ε - dε²/(d-1) + η}(f) ≤ Q^{1,μ}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`. -/
public theorem theorem1_unassisted_product {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty Z] (f : X → Y → Option Z)
    (μX : PMF X) (μY : PMF Y) (hd : 2 ≤ Fintype.card Z) {ε η : ℝ}
    (hε1 : ε ≤ 1 - 1 / (Fintype.card Z : ℝ)) (hη : 0 < η)
    (hsupp : ∀ x ∈ μX.support, ∀ y ∈ μY.support, (f x y).isSome) :
    let μ := μX.bind (fun x ↦ μY.map (fun y ↦ (x, y)))
    R1_dist (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) + η) f μ ≤
      Q1_dist ε f μ + (jrsExtraBits η : ℕ∞) := by
  classical
  intro μ
  cases hQ : Q1_dist ε f μ using ENat.recTopCoe with
  | top => simp
  | coe a =>
    obtain ⟨PQ, hPQ_err, hPQ_cost⟩ :=
      PaperLib.Communication.exists_quantumOneWay_of_distComplexity_le hQ.le
    have hdom := unassisted_alice_domination PQ μX
    obtain ⟨PC, hPC_cost, hPC_err⟩ :=
      pgm_jrs_conversion f μX PQ.alice PQ.alice_density PQ.bob PQ.msgQubits hη hdom
    have hPC_dist : PC.distError f μ ≤
        (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1)) + η := by
      rw [PC.distError_product f μX μY]
      let succY (y : Y) : ℝ :=
        ∑ x : X, (μX x).toReal *
          match f x y with
          | none => 0
          | some z => (PQ.bob y).densityProb (PQ.alice x) z
      have havg_succ : 1 - ε ≤ ∑ y : Y, (μY y).toReal * succY y := by
        have hq_eq : PQ.distError f μ =
            ∑ y : Y, (μY y).toReal * (1 - succY y) := by
          rw [PQ.distError_product f μX μY]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : y ∈ μY.support
          · congr 1
            have hsum1 : ∑ x : X, (μX x).toReal = 1 := Cslib.Probability.PMF.sum_toReal μX
            rw [← hsum1, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ μX.support
            · have hs := hsupp x hx y hy
              cases hf : f x y with
              | none => simp [hf] at hs
              | some z => rw [PQ.pointError_some hf]; ring
            · simp [(μX.apply_eq_zero_iff x).mpr hx]
          · simp [(μY.apply_eq_zero_iff y).mpr hy]
        have hsum1 : ∑ y : Y, (μY y).toReal = 1 := Cslib.Probability.PMF.sum_toReal μY
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1] at hq_eq
        linarith
      have hjensen :
          renesPgmBound (Fintype.card Z) (1 - ε) ≤
            ∑ y : Y, (μY y).toReal * renesPgmBound (Fintype.card Z) (succY y) :=
        (renesPgmBound_mono hd (by linarith) havg_succ).trans (by
          simpa only [smul_eq_mul] using
            (renesPgmBound_convexOn hd).map_sum_le (t := Finset.univ)
              (w := fun y ↦ (μY y).toReal) (p := succY)
              (fun _ _ ↦ ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal μY)
              (fun _ _ ↦ Set.mem_univ _))
      calc
        ∑ y : Y, (μY y).toReal * ∑ x : X, (μX x).toReal * PC.pointError f x y
            ≤ ∑ y : Y, (μY y).toReal *
                ((1 - renesPgmBound (Fintype.card Z) (succY y)) + η) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : y ∈ μY.support
          · exact mul_le_mul_of_nonneg_left (hPC_err y (fun x hx ↦ hsupp x hx y hy))
              ENNReal.toReal_nonneg
          · simp [(μY.apply_eq_zero_iff y).mpr hy]
        _ = (1 - ∑ y : Y, (μY y).toReal * renesPgmBound (Fintype.card Z) (succY y)) + η := by
          simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        _ ≤ (1 - renesPgmBound (Fintype.card Z) (1 - ε)) + η := by linarith
        _ = _ := by rw [renesPgmBound_one_sub hd]; ring
    have hR1 : R1_dist (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) + η) f μ ≤
        PC.commCost := enat_iInf_subtype_le hPC_dist
    have hcost : ((PQ.msgQubits + jrsExtraBits η : ℕ) : ℕ∞) ≤ (a : ℕ∞) + (jrsExtraBits η : ℕ∞) := by
      exact_mod_cast (show PQ.msgQubits + jrsExtraBits η ≤ a + jrsExtraBits η by omega)
    exact hR1.trans (hPC_cost.trans hcost)

/-- **Theorem 1 (Inequality 3)**: Entanglement-assisted worst-case-`y`:
`R^{1,μ_X}_{2ε - dε²/(d-1) + η}(f) ≤ 2 Q^{1,μ_X,*}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`. -/
public theorem theorem1_entangled_worstY {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]
    [Nonempty Z] (f : X → Y → Option Z)
    (μX : PMF X) (hd : 2 ≤ Fintype.card Z) {ε η : ℝ}
    (hε1 : ε ≤ 1 - 1 / (Fintype.card Z : ℝ)) (hη : 0 < η)
    (hsupp : ∀ x ∈ μX.support, ∀ y : Y, (f x y).isSome) :
    R1_worstY (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) + η) f μX ≤
      2 * Q1_star_worstY ε f μX + (jrsExtraBits η : ℕ∞) := by
  classical
  cases hQ : Q1_star_worstY ε f μX using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by norm_num : (2 : ℕ∞) ≠ 0), top_add]
    exact le_top
  | coe a =>
    obtain ⟨PQ, hPQ_err, hPQ_cost⟩ :=
      PaperLib.Communication.exists_entangledQuantumOneWay_of_worstYComplexity_le hQ.le
    have hdom := entangled_bobState_domination PQ μX
    obtain ⟨PC, hPC_cost, hPC_err⟩ :=
      pgm_jrs_conversion f μX PQ.bobState PQ.bobState_isDensityMatrix PQ.bob
        (2 * PQ.msgQubits) hη hdom
    have hPC_worstY : ∀ y : Y, ∑ x : X, (μX x).toReal * PC.pointError f x y ≤
        (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1)) + η := by
      intro y
      have hsucc : 1 - ε ≤ ∑ x : X, (μX x).toReal *
          match f x y with
          | none => 0
          | some z => (PQ.bob y).densityProb (PQ.bobState x) z := by
        have h1 := hPQ_err y
        have hsum1 : ∑ x : X, (μX x).toReal = 1 := Cslib.Probability.PMF.sum_toReal μX
        have h2 : ∑ x : X, (μX x).toReal * PQ.pointError f x y =
            1 - ∑ x : X, (μX x).toReal *
              match f x y with
              | none => 0
              | some z => (PQ.bob y).densityProb (PQ.bobState x) z := by
          rw [← hsum1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ μX.support
          · have hs := hsupp x hx y
            cases hf : f x y with
            | none => simp [hf] at hs
            | some z => rw [PQ.pointError_some hf]; ring
          · simp [(μX.apply_eq_zero_iff x).mpr hx]
        linarith
      calc
        ∑ x : X, (μX x).toReal * PC.pointError f x y
            ≤ (1 - renesPgmBound (Fintype.card Z)
                (∑ x : X, (μX x).toReal *
                  match f x y with
                  | none => 0
                  | some z => (PQ.bob y).densityProb (PQ.bobState x) z)) + η :=
          hPC_err y (fun x hx ↦ hsupp x hx y)
        _ ≤ (1 - renesPgmBound (Fintype.card Z) (1 - ε)) + η := by
          linarith [renesPgmBound_mono hd (by linarith) hsucc]
        _ = _ := by rw [renesPgmBound_one_sub hd]; ring
    have hR1 : R1_worstY (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) +
      η) f μX ≤
        PC.commCost := enat_iInf_subtype_le hPC_worstY
    have hcost : ((2 * PQ.msgQubits + jrsExtraBits η : ℕ) : ℕ∞) ≤
        2 * (a : ℕ∞) + (jrsExtraBits η : ℕ∞) := by
      exact_mod_cast (show 2 * PQ.msgQubits + jrsExtraBits η ≤ 2 * a + jrsExtraBits η by omega)
    exact hR1.trans (hPC_cost.trans hcost)

/-- **Theorem 1 (Inequality 4)**: Unassisted worst-case-`y`:
`R^{1,μ_X}_{2ε - dε²/(d-1) + η}(f) ≤ Q^{1,μ_X}_ε(f) + ⌈log₂ max(1, ln(1/η))⌉`. -/
public theorem theorem1_unassisted_worstY {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]
    [Nonempty Z] (f : X → Y → Option Z)
    (μX : PMF X) (hd : 2 ≤ Fintype.card Z) {ε η : ℝ}
    (hε1 : ε ≤ 1 - 1 / (Fintype.card Z : ℝ)) (hη : 0 < η)
    (hsupp : ∀ x ∈ μX.support, ∀ y : Y, (f x y).isSome) :
    R1_worstY (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) + η) f μX ≤
      Q1_worstY ε f μX + (jrsExtraBits η : ℕ∞) := by
  classical
  cases hQ : Q1_worstY ε f μX using ENat.recTopCoe with
  | top => simp
  | coe a =>
    obtain ⟨PQ, hPQ_err, hPQ_cost⟩ :=
      PaperLib.Communication.exists_quantumOneWay_of_worstYComplexity_le hQ.le
    have hdom := unassisted_alice_domination PQ μX
    obtain ⟨PC, hPC_cost, hPC_err⟩ :=
      pgm_jrs_conversion f μX PQ.alice PQ.alice_density PQ.bob PQ.msgQubits hη hdom
    have hPC_worstY : ∀ y : Y, ∑ x : X, (μX x).toReal * PC.pointError f x y ≤
        (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1)) + η := by
      intro y
      have hsucc : 1 - ε ≤ ∑ x : X, (μX x).toReal *
          match f x y with
          | none => 0
          | some z => (PQ.bob y).densityProb (PQ.alice x) z := by
        have h1 := hPQ_err y
        have hsum1 : ∑ x : X, (μX x).toReal = 1 := Cslib.Probability.PMF.sum_toReal μX
        have h2 : ∑ x : X, (μX x).toReal * PQ.pointError f x y =
            1 - ∑ x : X, (μX x).toReal *
              match f x y with
              | none => 0
              | some z => (PQ.bob y).densityProb (PQ.alice x) z := by
          rw [← hsum1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ μX.support
          · have hs := hsupp x hx y
            cases hf : f x y with
            | none => simp [hf] at hs
            | some z => rw [PQ.pointError_some hf]; ring
          · simp [(μX.apply_eq_zero_iff x).mpr hx]
        linarith
      calc
        ∑ x : X, (μX x).toReal * PC.pointError f x y
            ≤ (1 - renesPgmBound (Fintype.card Z)
                (∑ x : X, (μX x).toReal *
                  match f x y with
                  | none => 0
                  | some z => (PQ.bob y).densityProb (PQ.alice x) z)) + η :=
          hPC_err y (fun x hx ↦ hsupp x hx y)
        _ ≤ (1 - renesPgmBound (Fintype.card Z) (1 - ε)) + η := by
          linarith [renesPgmBound_mono hd (by linarith) hsucc]
        _ = _ := by rw [renesPgmBound_one_sub hd]; ring
    have hR1 : R1_worstY (2 * ε - (Fintype.card Z : ℝ) * ε ^ 2 / ((Fintype.card Z : ℝ) - 1) +
      η) f μX ≤
        PC.commCost := enat_iInf_subtype_le hPC_worstY
    have hcost : ((PQ.msgQubits + jrsExtraBits η : ℕ) : ℕ∞) ≤ (a : ℕ∞) + (jrsExtraBits η : ℕ∞) := by
      exact_mod_cast (show PQ.msgQubits + jrsExtraBits η ≤ a + jrsExtraBits η by omega)
    exact hR1.trans (hPC_cost.trans hcost)

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 1 (`f = XOR` on `Bool × Bool`,
uniform product distribution, `d = 2`, `ε = 1/4`, `η = 1/8`). -/
public theorem theorem1_nonvacuous :
    let f : Bool → Bool → Option Bool := fun x y ↦ some (xor x y)
    let μX : PMF Bool := PMF.uniformOfFintype Bool
    let μY : PMF Bool := PMF.uniformOfFintype Bool
    let μ := μX.bind (fun x ↦ μY.map (fun y ↦ (x, y)))
    2 ≤ Fintype.card Bool ∧
    (0 : ℝ) ≤ (1 / 4 : ℝ) ∧
    (1 / 4 : ℝ) ≤ 1 - 1 / (Fintype.card Bool : ℝ) ∧
    (0 : ℝ) < (1 / 8 : ℝ) ∧
    (∀ x ∈ μX.support, ∀ y ∈ μY.support, (f x y).isSome) ∧
    R1_dist (2 * (1 / 4 : ℝ) - (Fintype.card Bool : ℝ) * (1 / 4 : ℝ) ^ 2 /
      ((Fintype.card Bool : ℝ) - 1) + (1 / 8 : ℝ)) f μ ≤
      2 * Q1_star_dist (1 / 4 : ℝ) f μ + (jrsExtraBits (1 / 8 : ℝ) : ℕ∞) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, fun _ _ _ _ ↦ rfl, ?_⟩
  exact theorem1_entangled_product _ _ _ (by decide) (by norm_num) (by norm_num)
    (fun _ _ _ _ ↦ rfl)

end Theorem1

end Papers.arxiv_2107_11623
