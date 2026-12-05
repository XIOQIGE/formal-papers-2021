module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.MatrixForm
public import Papers.arxiv_2101_07846.Tableaus

/-!
# Counterexamples and Sharp Repairs for Source Statement Discrepancies

Formal counterexamples on genuine carriers satisfying all standing assumptions (`IsSmoothLipschitz`
and `IsSplitODESolution`), disproofs, and sharp repaired theorems for the three statement
discrepancies recorded in `README.md#formalization-notes` for Schütz–Seal–Zeifang
(*Parallel-in-time high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`).

## Main declarations

- Discrepancy 1 (`sec_algorithm.tex:124`, upper integration limit `t^{n+1}` vs `t^n + c_l Δt`):
  - `constOneSplitODE`, `isSmoothLipschitz_constOneSplitODE`,
    `isSplitODESolution_constOneSplitODE`: smooth `0`-Lipschitz constant-flux `SplitODE ℝ`
    (`w' = 1`, `w(0) = 0`) satisfying all standing assumptions (``).
  - `rkQuad_hbTableau6_const_one_zero`, `rkQuad_hbTableau6_const_one_one`,
    `const_flux_integral_and_rkQuad_hbTableau6`, `erratum_quadrature_upper_limit_disproof`,
    `erratum_quadrature_upper_limit_disproof_zero`: disproofs of an `O(Δt^7)` error bound against
    `∫ t in 0..Δt, constOneSplitODE.phi (id t)` at stages `l = 1` and `l = 0`.
  - `repaired_quadrature_hbTableau6`, `repaired_quadrature_const_one_eq_zero`: sharp repaired
    `O(Δt^7)` bound on `[t₀, t₀ + Δt * hbTableau6.nodes l]` via
    `norm_integral_sub_rkQuad_hermiteBirkhoff`, specializing to exact equality on `w' = 1`.
- Discrepancy 2 (`sec_algorithm.tex:175`, `sec_parallel.tex:56` (`\eqref{eq:lo-parallel}`),
  `sec_results_modifications.tex:45`, `sec_convergence_analysis.tex:321` footnote, indexing and
  dimension mismatches):
  - `erratum_block_row_index_exceeds_dim`, `erratum_block_row_footnote_disproof`,
    `repaired_block_row_upper_le`, `repaired_block_row_range`: disproof and sharp repair of the
    block-row index range inside an `s * (kmax + 1)` matrix.
  - `erratum_rkQuad_arity_mismatch`, `repaired_rkQuad_stage_arity`: disproof of `s + 1` vs `s`
    quadrature call-site arity and consistent `Fin (M + 1)` arity of `rkQuad`.
- Discrepancy 3 (`sec_convergence_analysis.tex:273`, `A^j = A^∞` threshold `j ≥ kmax - 1`):
  - `erratum_matA_pow_zero_ne_matAInf`, `erratum_matA_pow_eq_matAInf_disproof`,
    `erratum_matA_pow_zero_ne_matAInf_tableaus`: counterexample at `kmax = 1, j = 0` for every
    `1 ≤ M` (covering `hbTableau4`, `hbTableau6`, `hbTableau8`).
  - `matA_pow_eq_matAInf_iff`: exact equivalence `matA kmax M ^ j = matAInf kmax M ↔
    max 1 (kmax - 1) ≤ j` for `1 ≤ M`.

## Source correspondence

- `sec_algorithm.tex:124`:
  `erratum_quadrature_upper_limit_disproof`, `repaired_quadrature_hbTableau6`.
- `sec_algorithm.tex:175`,
  `sec_parallel.tex:56` (`\eqref{eq:lo-parallel}`),
  `sec_results_modifications.tex:45`,
  `sec_convergence_analysis.tex:321`:
  `erratum_block_row_footnote_disproof`, `erratum_rkQuad_arity_mismatch`,
  `repaired_block_row_range`, `repaired_rkQuad_stage_arity`.
- `sec_convergence_analysis.tex:273`:
  `erratum_matA_pow_eq_matAInf_disproof`, `matA_pow_eq_matAInf_iff`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Discrepancy 1: Stage Quadrature Upper Integration Limit (`sec_algorithm.tex:124`) -/

section QuadratureUpperLimit

/-- Canonical constant-flux split ODE `w'(t) = 1 + 0`, `w(0) = 0` on `[0, 1]`. -/
def constOneSplitODE : SplitODE ℝ where
  phiI := fun _ ↦ 1
  phiE := fun _ ↦ 0
  w0 := 0
  tend := 1

/-- Definitional unfolding of `constOneSplitODE`. -/
lemma constOneSplitODE_def :
    constOneSplitODE = ⟨fun _ ↦ 1, fun _ ↦ 0, 0, 1⟩ := by rfl

@[simp, grind =] lemma constOneSplitODE_phiI : constOneSplitODE.phiI = fun _ ↦ 1 := by rfl
@[simp, grind =] lemma constOneSplitODE_phiE : constOneSplitODE.phiE = fun _ ↦ 0 := by rfl
@[simp, grind =] lemma constOneSplitODE_w0 : constOneSplitODE.w0 = 0 := by rfl
@[simp, grind =] lemma constOneSplitODE_tend : constOneSplitODE.tend = 1 := by rfl

lemma constOneSplitODE_phi (x : ℝ) : constOneSplitODE.phi x = 1 := by simp

lemma constOneSplitODE_dotPhi (x : ℝ) : constOneSplitODE.dotPhi x = 0 := by
  simp [SplitODE.dotPhi_apply, SplitODE.dPhii_apply, SplitODE.dPhie_apply]

/-- `constOneSplitODE` satisfies all standing smoothness and Lipschitz assumptions
(`IsSmoothLipschitz constOneSplitODE 0 0 0 0`). -/
theorem isSmoothLipschitz_constOneSplitODE :
    IsSmoothLipschitz constOneSplitODE 0 0 0 0 := by
  rw [isSmoothLipschitz_iff]
  have hdI : constOneSplitODE.dPhii = fun _ ↦ 0 := by ext x; simp [SplitODE.dPhii_apply]
  have hdE : constOneSplitODE.dPhie = fun _ ↦ 0 := by ext x; simp [SplitODE.dPhie_apply]
  refine ⟨contDiff_const, contDiff_const, LipschitzWith.const 1, LipschitzWith.const 0, ?_, ?_⟩
  · rw [hdI]; exact LipschitzWith.const 0
  · rw [hdE]; exact LipschitzWith.const 0

/-- The identity trajectory `w(t) = t` is the exact classical solution of `constOneSplitODE` on
`[0, 1]`. -/
theorem isSplitODESolution_constOneSplitODE :
    IsSplitODESolution constOneSplitODE id := by
  rw [isSplitODESolution_iff]
  exact ⟨continuous_id.continuousOn,
    fun t _ ↦ by simpa using (hasDerivAt_id t : HasDerivAt (id : ℝ → ℝ) (1 : ℝ) t), by simp⟩

/-- Exact evaluation of `rkQuad hbTableau6` at stage `l = 0` on `constOneSplitODE`:
`rkQuad hbTableau6 dt (fun _ ↦ 1) (fun _ ↦ 0) 0 = 0`. -/
theorem rkQuad_hbTableau6_const_one_zero (dt : ℝ) :
    rkQuad hbTableau6 dt (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 = 0 := by
  rw [rkQuad_apply, hbTableau6_def, Fin.sum_univ_three]
  norm_num

/-- Exact evaluation of `rkQuad hbTableau6` at stage `l = 1` on `constOneSplitODE`:
`rkQuad hbTableau6 dt (fun _ ↦ 1) (fun _ ↦ 0) 1 = dt / 2`. -/
theorem rkQuad_hbTableau6_const_one_one (dt : ℝ) :
    rkQuad hbTableau6 dt (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 1 = dt / 2 := by
  rw [rkQuad_apply, hbTableau6_def, Fin.sum_univ_three]
  norm_num
  ring

/-- Combined constant-flux ODE `w' = 1` exact comparison for `hbTableau6`:
`∫ t in (0 : ℝ)..dt, constOneSplitODE.phi (id t) = dt`, whereas `rkQuad hbTableau6` evaluates to
`0` at stage `l = 0` and `dt / 2` at stage `l = 1`. -/
theorem const_flux_integral_and_rkQuad_hbTableau6 (dt : ℝ) :
    (∫ t in (0 : ℝ)..dt, constOneSplitODE.phi (id t)) = dt ∧
      rkQuad hbTableau6 dt (fun j ↦ constOneSplitODE.phi (id (dt * hbTableau6.nodes j)))
        (fun j ↦ constOneSplitODE.dotPhi (id (dt * hbTableau6.nodes j))) 0 = 0 ∧
      rkQuad hbTableau6 dt (fun j ↦ constOneSplitODE.phi (id (dt * hbTableau6.nodes j)))
        (fun j ↦ constOneSplitODE.dotPhi (id (dt * hbTableau6.nodes j))) 1 = dt / 2 := by
  simp only [constOneSplitODE_phi, constOneSplitODE_dotPhi]
  exact ⟨by simp, rkQuad_hbTableau6_const_one_zero dt, rkQuad_hbTableau6_const_one_one dt⟩

private lemma not_exists_dt7_bound_of_linear_error (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ {dt : ℝ}, 0 < dt → ‖f dt‖ = c * dt) :
    ¬ ∃ C dt₀ : ℝ, 0 < dt₀ ∧ ∀ {N : ℕ}, 0 < N → stepSize 1 N ≤ dt₀ →
      ‖f (stepSize 1 N)‖ ≤ C * (stepSize 1 N) ^ 7 := by
  rintro ⟨C, dt₀, hdt₀, hbound⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 / dt₀) (max (C / c) 1))
  have h1_lt : (1 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
  have hN : 0 < N := by exact_mod_cast (zero_lt_one.trans h1_lt)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdt_pos : 0 < stepSize 1 N := stepSize_pos zero_lt_one hN
  have hdt_le_one : stepSize 1 N ≤ 1 := by
    rw [stepSize_apply, div_le_one hN_pos]
    exact h1_lt.le
  have hdt_le : stepSize 1 N ≤ dt₀ := by
    have hinv : 1 / dt₀ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    rw [stepSize_apply, div_le_iff₀ hN_pos]
    exact ((div_lt_iff₀' hdt₀).mp hinv).le
  have hle := hbound hN hdt_le
  rw [hf hdt_pos] at hle
  have hle6 : c ≤ C * (stepSize 1 N) ^ 6 := by
    have hmul : c * stepSize 1 N ≤ (C * (stepSize 1 N) ^ 6) * stepSize 1 N := by
      simpa [pow_succ, mul_assoc] using hle
    exact le_of_mul_le_mul_right hmul hdt_pos
  rcases le_or_gt C 0 with hC | hC
  · have hnonpos : C * (stepSize 1 N) ^ 6 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (pow_nonneg hdt_pos.le 6)
    linarith
  · have hpow6 : (stepSize 1 N) ^ 6 ≤ stepSize 1 N := by
      simpa using pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by decide : 1 ≤ 6)
    have hCdt_lt : C * stepSize 1 N < c := by
      have hCc : C / c < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
      rw [stepSize_apply, mul_one_div, div_lt_iff₀ hN_pos]
      exact (div_lt_iff₀' hc).mp hCc
    have hC6 : C * (stepSize 1 N) ^ 6 ≤ C * stepSize 1 N :=
      mul_le_mul_of_nonneg_left hpow6 hC.le
    linarith

/-- Disproof of the literal stage quadrature claim at `sec_algorithm.tex:124` for `hbTableau6`
(`q = 6`, `s = 3`, `c₁ = 1/2`) at stage `l = 1` on `constOneSplitODE` (which satisfies
`isSmoothLipschitz_constOneSplitODE` and `isSplitODESolution_constOneSplitODE`): the error against
`∫ t in 0..Δt, constOneSplitODE.phi (id t)` is `Δt / 2`, refuting any `O(Δt^7)` bound. -/
theorem erratum_quadrature_upper_limit_disproof :
    ¬ ∃ C dt₀ : ℝ, 0 < dt₀ ∧ ∀ {N : ℕ}, 0 < N → stepSize 1 N ≤ dt₀ →
      ‖(∫ t in (0 : ℝ)..(stepSize 1 N), constOneSplitODE.phi (id t)) -
          rkQuad hbTableau6 (stepSize 1 N)
            (fun j ↦ constOneSplitODE.phi (id (stepSize 1 N * hbTableau6.nodes j)))
            (fun j ↦ constOneSplitODE.dotPhi (id (stepSize 1 N * hbTableau6.nodes j))) 1‖ ≤
        C * (stepSize 1 N) ^ 7 := by
  refine not_exists_dt7_bound_of_linear_error
    (fun dt ↦ (∫ t in (0 : ℝ)..dt, constOneSplitODE.phi (id t)) -
      rkQuad hbTableau6 dt
        (fun j ↦ constOneSplitODE.phi (id (dt * hbTableau6.nodes j)))
        (fun j ↦ constOneSplitODE.dotPhi (id (dt * hbTableau6.nodes j))) 1)
    (by norm_num : (0 : ℝ) < 1 / 2) ?_
  intro dt hdt
  rw [(const_flux_integral_and_rkQuad_hbTableau6 dt).1,
    (const_flux_integral_and_rkQuad_hbTableau6 dt).2.2, Real.norm_eq_abs]
  have hsub : dt - dt / 2 = (1 / 2) * dt := by ring
  rw [hsub, abs_of_pos (mul_pos (by norm_num) hdt)]

/-- Disproof of the literal stage quadrature claim at `sec_algorithm.tex:124` for `hbTableau6`
at stage `l = 0` (`c₀ = 0`) on `constOneSplitODE`: the error against
`∫ t in 0..Δt, constOneSplitODE.phi (id t)` is `Δt`, refuting any `O(Δt^7)` bound. -/
theorem erratum_quadrature_upper_limit_disproof_zero :
    ¬ ∃ C dt₀ : ℝ, 0 < dt₀ ∧ ∀ {N : ℕ}, 0 < N → stepSize 1 N ≤ dt₀ →
      ‖(∫ t in (0 : ℝ)..(stepSize 1 N), constOneSplitODE.phi (id t)) -
          rkQuad hbTableau6 (stepSize 1 N)
            (fun j ↦ constOneSplitODE.phi (id (stepSize 1 N * hbTableau6.nodes j)))
            (fun j ↦ constOneSplitODE.dotPhi (id (stepSize 1 N * hbTableau6.nodes j))) 0‖ ≤
        C * (stepSize 1 N) ^ 7 := by
  refine not_exists_dt7_bound_of_linear_error
    (fun dt ↦ (∫ t in (0 : ℝ)..dt, constOneSplitODE.phi (id t)) -
      rkQuad hbTableau6 dt
        (fun j ↦ constOneSplitODE.phi (id (dt * hbTableau6.nodes j)))
        (fun j ↦ constOneSplitODE.dotPhi (id (dt * hbTableau6.nodes j))) 0)
    zero_lt_one ?_
  intro dt hdt
  rw [(const_flux_integral_and_rkQuad_hbTableau6 dt).1,
    (const_flux_integral_and_rkQuad_hbTableau6 dt).2.1, sub_zero, one_mul, Real.norm_eq_abs,
    abs_of_pos hdt]

/-- Repaired stage quadrature error bound (`sec_algorithm.tex:124`) specialized to `hbTableau6`
(`M = 2`, `q = 6`): integrating `ode.phi ∘ w` over `[t₀, t₀ + dt * hbTableau6.nodes l]` yields an
`O(dt^7)` bound via `norm_integral_sub_rkQuad_hermiteBirkhoff`. -/
theorem repaired_quadrature_hbTableau6 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ode : SplitODE E) {t₀ dt B : ℝ}
    (hdt : 0 < dt) (hI : ContDiff ℝ ∞ ode.phiI) (hE : ContDiff ℝ ∞ ode.phiE) {w : ℝ → E}
    (hw : ContDiffOn ℝ 6 w (Set.Icc t₀ (t₀ + dt)))
    (hw_ode : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      HasDerivWithinAt w (ode.phi (w t)) (Set.Icc t₀ (t₀ + dt)) t)
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin 6 (fun τ ↦ ode.phi (w τ)) (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B)
    (l : Fin 3) :
    ‖(∫ t in t₀..(t₀ + dt * hbTableau6.nodes l), ode.phi (w t)) -
        rkQuad hbTableau6 dt (fun j ↦ ode.phi (w (t₀ + dt * hbTableau6.nodes j)))
          (fun j ↦ ode.dotPhi (w (t₀ + dt * hbTableau6.nodes j))) l‖ ≤
      (1 + hbTableau6.rowSumNorm1 + 6 * hbTableau6.rowSumNorm2) /
        ((6 : ℕ).factorial : ℝ) * B * dt ^ 7 := by
  have hbound := norm_integral_sub_rkQuad_hermiteBirkhoff ode 2 hdt hI hE
    (by simpa using hw) hw_ode (by simpa using hB) l
  rw [← hbTableau6_eq_hermiteBirkhoff] at hbound
  have hmul : (2 : ℝ) * ((2 + 1 : ℕ) : ℝ) = 6 := by norm_num
  have hcast : 2 * (2 + 1) = 6 := by decide
  rw [hcast, hmul] at hbound
  exact hbound

/-- Repaired quadrature on `constOneSplitODE`: for `0 < dt`, applying
`repaired_quadrature_hbTableau6` with `B = 0` yields exact equality at every stage `l : Fin 3`
over `[0, dt * hbTableau6.nodes l]`. -/
theorem repaired_quadrature_const_one_eq_zero {dt : ℝ} (hdt : 0 < dt) (l : Fin 3) :
    (∫ t in (0 : ℝ)..(dt * hbTableau6.nodes l), constOneSplitODE.phi (id t)) =
      rkQuad hbTableau6 dt (fun j ↦ constOneSplitODE.phi (id (dt * hbTableau6.nodes j)))
        (fun j ↦ constOneSplitODE.dotPhi (id (dt * hbTableau6.nodes j))) l := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (0 + dt),
      HasDerivWithinAt (id : ℝ → ℝ) (constOneSplitODE.phi (id t)) (Set.Icc (0 : ℝ) (0 + dt)) t := by
    intro t _
    rw [constOneSplitODE_phi]
    exact (hasDerivAt_id t).hasDerivWithinAt
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) (0 + dt),
      ‖iteratedDerivWithin 6 (fun τ ↦ constOneSplitODE.phi (id τ))
        (Set.Icc (0 : ℝ) (0 + dt)) t‖ ≤ 0 := by
    intro t _
    have hconst : (fun τ ↦ constOneSplitODE.phi (id τ)) = fun _ ↦ (1 : ℝ) :=
      funext fun τ ↦ constOneSplitODE_phi τ
    rw [hconst, iteratedDerivWithin_const]
    norm_num
  have hsm := isSmoothLipschitz_constOneSplitODE
  rw [isSmoothLipschitz_iff] at hsm
  have hbound := repaired_quadrature_hbTableau6 constOneSplitODE hdt hsm.1 hsm.2.1
    contDiff_id.contDiffOn hderiv hB l
  have hnorm0 :
      ‖(∫ t in (0 : ℝ)..(0 + dt * hbTableau6.nodes l), constOneSplitODE.phi (id t)) -
          rkQuad hbTableau6 dt (fun j ↦ constOneSplitODE.phi (id (0 + dt * hbTableau6.nodes j)))
            (fun j ↦ constOneSplitODE.dotPhi (id (0 + dt * hbTableau6.nodes j))) l‖ = 0 :=
    le_antisymm (by simpa only [mul_zero, zero_mul] using hbound) (norm_nonneg _)
  have hsub := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  simpa only [zero_add] using hsub

end QuadratureUpperLimit

/-! ### Discrepancy 2: Block-Row Indexing and `\II_l` Arity Mismatches -/

section IndexingAndDimension

/-- Counterexample to the `sec_convergence_analysis.tex:321` footnote index formula at
`s = 2`, `kmax = 1`, `k = 1`: the written upper row `(k + 1) * (s + 1) = 6` exceeds the block
matrix dimension `s * (kmax + 1) = 4`. -/
theorem erratum_block_row_index_exceeds_dim :
    let s := 2
    let kmax := 1
    let k := 1
    k ≤ kmax ∧ (k + 1) * (s + 1) > s * (kmax + 1) := by
  decide

/-- Disproof of the universal block-row indexing inequality in the
`sec_convergence_analysis.tex:321` footnote (rows `k * (s + 1) + 1 .. (k + 1) * (s + 1)` inside an
`s * (kmax + 1)` matrix) for `1 ≤ s`, `1 ≤ kmax`, and `k ≤ kmax`. -/
theorem erratum_block_row_footnote_disproof :
    ¬ ∀ s kmax k : ℕ, 1 ≤ s → 1 ≤ kmax → k ≤ kmax →
      (k + 1) * (s + 1) ≤ s * (kmax + 1) := by
  intro h
  have hle := h 2 1 1 (by omega) le_rfl le_rfl
  have hex : (1 + 1) * (2 + 1) > 2 * (1 + 1) := erratum_block_row_index_exceeds_dim.2
  omega

/-- Repaired block-row bounds for the `sec_convergence_analysis.tex:321` footnote: for `k ≤ kmax`,
block-row `k` covers 1-indexed rows `k * s + 1 .. (k + 1) * s`, having width `s` and upper
endpoint `(k + 1) * s ≤ s * (kmax + 1)`. -/
theorem repaired_block_row_upper_le (s kmax k : ℕ) (hk : k ≤ kmax) :
    (k + 1) * s - k * s = s ∧ (k + 1) * s ≤ s * (kmax + 1) := by
  refine ⟨by rw [add_mul, one_mul, Nat.add_sub_cancel_left], ?_⟩
  rw [mul_comm s (kmax + 1)]
  exact Nat.mul_le_mul_right s (Nat.succ_le_succ hk)

/-- Repaired dimension and row indexing on the flattened matrix domain
`Fin (kmax + 1) × Fin (M + 1)` of `matA kmax M` (`s = M + 1`): the index space has cardinality
`(M + 1) * (kmax + 1)`, and every `(k, l)` maps into `[k.1 * (M + 1) + 1, (k.1 + 1) * (M + 1)]`
within `(M + 1) * (kmax + 1)`. -/
theorem repaired_block_row_range (kmax M : ℕ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    Fintype.card (Fin (kmax + 1) × Fin (M + 1)) = (M + 1) * (kmax + 1) ∧
      k.1 * (M + 1) + 1 ≤ k.1 * (M + 1) + l.1 + 1 ∧
      k.1 * (M + 1) + l.1 + 1 ≤ (k.1 + 1) * (M + 1) ∧
      (k.1 + 1) * (M + 1) ≤ (M + 1) * (kmax + 1) := by
  have hk : k.1 ≤ kmax := Nat.lt_succ_iff.mp k.2
  have hl : l.1 + 1 ≤ M + 1 := l.2
  have hrep := (repaired_block_row_upper_le (M + 1) kmax k.1 hk).2
  refine ⟨by simp [Fintype.card_prod, mul_comm], by omega, ?_, hrep⟩
  rw [add_mul, one_mul]
  omega

/-- Disproof of arity compatibility at `sec_algorithm.tex:175` (`\eqref{eq:correct}`),
`sec_parallel.tex:56` (`\eqref{eq:lo-parallel}`), and `sec_results_modifications.tex:45`
(`\eqref{eq:correctmod}`): `s + 1` zero-indexed arguments (`0, 1, ..., s`) cannot match an
`s`-stage quadrature signature (`s + 1 ≠ s` and no equivalence `Fin (s + 1) ≃ Fin s` exists). -/
theorem erratum_rkQuad_arity_mismatch (s : ℕ) :
    s + 1 ≠ s ∧
      Fintype.card (Fin (s + 1)) ≠ Fintype.card (Fin s) ∧
      ¬ Nonempty (Fin (s + 1) ≃ Fin s) := by
  refine ⟨Nat.succ_ne_self s, by simp, ?_⟩
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e
  simp at hcard

/-- Repaired quadrature arity in `rkQuad`: an `(M + 1)`-stage tableau takes `M + 1` zero-indexed
stage arguments in `Fin (M + 1)` (`s = M + 1`). -/
theorem repaired_rkQuad_stage_arity {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ)
    (fVals dfVals : Fin (M + 1) → E) (l : Fin (M + 1)) :
    Fintype.card (Fin (M + 1)) = M + 1 ∧
      rkQuad T dt fVals dfVals l =
        dt • ∑ j : Fin (M + 1), T.matrix1 l j • fVals j +
          dt ^ 2 • ∑ j : Fin (M + 1), T.matrix2 l j • dfVals j :=
  ⟨Fintype.card_fin (M + 1), rkQuad_apply T dt fVals dfVals l⟩

end IndexingAndDimension

/-! ### Discrepancy 3: Stabilization Threshold `A^j = A^∞` (`sec_convergence_analysis.tex:273`) -/

section MatrixStabilizationThreshold

private lemma matA_pow_zero_ne_matAInf_of_one_le {kmax M : ℕ} (hM : 1 ≤ M) :
    matA kmax M ^ 0 ≠ matAInf kmax M := by
  intro heq
  have h00 := congr_fun (congr_fun heq (0, 0)) (0, 0)
  have hne : (0 : Fin (M + 1)) ≠ Fin.last M := by
    intro h0
    have hval := congr_arg Fin.val h0
    simp only [Fin.val_zero, Fin.val_last] at hval
    omega
  rw [pow_zero, Matrix.one_apply_eq, matAInf_apply] at h00
  simp only [hne, and_false, ↓reduceIte] at h00
  norm_num at h00

/-- Counterexample to the `sec_convergence_analysis.tex:273` threshold `j ≥ kmax - 1`: for every
`M ≥ 1` (`s = M + 1 ≥ 2`, covering `hbTableau4`, `hbTableau6`, and `hbTableau8`), at `kmax = 1`
and `j = 0` (where `j ≥ kmax - 1` holds), `matA 1 M ^ 0 ≠ matAInf 1 M`. -/
theorem erratum_matA_pow_zero_ne_matAInf {M : ℕ} (hM : 1 ≤ M) :
    matA 1 M ^ 0 ≠ matAInf 1 M :=
  matA_pow_zero_ne_matAInf_of_one_le hM

/-- Refutation of `∀ kmax ≥ 1, ∀ j ≥ kmax - 1, matA kmax M ^ j = matAInf kmax M` for `M ≥ 1`. -/
theorem erratum_matA_pow_eq_matAInf_disproof {M : ℕ} (hM : 1 ≤ M) :
    ¬ ∀ kmax j : ℕ, 1 ≤ kmax → kmax - 1 ≤ j → matA kmax M ^ j = matAInf kmax M := by
  intro h
  exact erratum_matA_pow_zero_ne_matAInf hM (h 1 0 le_rfl (by omega))

/-- Concrete counterexample instances of `erratum_matA_pow_zero_ne_matAInf` for `hbTableau4`
(`M = 1`), `hbTableau6` (`M = 2`), and `hbTableau8` (`M = 3`). -/
theorem erratum_matA_pow_zero_ne_matAInf_tableaus :
    matA 1 1 ^ 0 ≠ matAInf 1 1 ∧
      matA 1 2 ^ 0 ≠ matAInf 1 2 ∧
      matA 1 3 ^ 0 ≠ matAInf 1 3 :=
  ⟨erratum_matA_pow_zero_ne_matAInf (by omega),
    erratum_matA_pow_zero_ne_matAInf (by omega),
    erratum_matA_pow_zero_ne_matAInf (by omega)⟩

/-- Sharp stabilization characterization (`sec_convergence_analysis.tex:273` repaired): for every
`kmax : ℕ` and every `M ≥ 1` (`s = M + 1 ≥ 2`), `matA kmax M ^ j = matAInf kmax M` if and only
if `max 1 (kmax - 1) ≤ j`, proving the optimality of `matA_pow_eq_matAInf`. -/
theorem matA_pow_eq_matAInf_iff {kmax M j : ℕ} (hM : 1 ≤ M) :
    matA kmax M ^ j = matAInf kmax M ↔ max 1 (kmax - 1) ≤ j := by
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact absurd heq (matA_pow_zero_ne_matAInf_of_one_le hM)
    · refine max_le hjpos ?_
      by_contra hlt
      have hjlt : j < kmax - 1 := Nat.lt_of_not_ge hlt
      have hkmax2 : 2 ≤ kmax := by omega
      let k : Fin (kmax + 1) := ⟨1, by omega⟩
      have hk1 : k.1 ≠ 0 := by simp [k]
      have hentry := congr_fun (congr_fun heq (k, 0)) (Fin.last kmax, Fin.last M)
      rw [matA_pow_apply_of_pos kmax M hjpos, matAInf_apply] at hentry
      simp only [hk1, ite_false, and_true] at hentry
      have hsrc_eq : Fin.last kmax = iterSrcIdx kmax j k := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hentry
        norm_num at hentry
      have hval := congr_arg Fin.val hsrc_eq
      rw [Fin.val_last, iterSrcIdx_val_of_ne_zero j hk1] at hval
      simp only [k] at hval
      omega
  · exact matA_pow_eq_matAInf kmax M j

end MatrixStabilizationThreshold

end Papers.arxiv_2101_07846
