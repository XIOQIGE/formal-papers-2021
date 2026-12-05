module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Riccati Stability and Repaired Stabilizability Equivalences

Convergence and stability theory for the scalar generalized difference and algebraic Riccati
equations of $\mathrm{ARMA}(a,c)$ AGN channels, together with repaired detectability and
stabilizability equivalences along the $K_Z = 0$ boundary in `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.existsUnique_isARESol_of_isDetectable_of_isStabilizable`,
  `Papers.arxiv_2106_04969.tendsto_tiDreSeq_of_isDetectable_of_isStabilizable`,
  `Papers.arxiv_2106_04969.existsUnique_stabilizingARE_tendsto_of_isDetectable_of_isStabilizable`:
  global convergence of `tiDreSeq` from any $K_0 \ge 0$ to the unique stabilizing ARE solution.
- `Papers.arxiv_2106_04969.isARESol_zero_kZ_zero`,
  `Papers.arxiv_2106_04969.tiDreSeq_zero_kZ_zero`,
  `Papers.arxiv_2106_04969.isStabilizingARE_zero_kZ_zero_iff`,
  `Papers.arxiv_2106_04969.isStabilizingARE_kZ_zero_iff_eq_zero`,
  `Papers.arxiv_2106_04969.exists_pos_isStabilizingARE_of_kZ_zero_of_one_lt_abs`,
  `Papers.arxiv_2106_04969.tendsto_tiDreSeq_zero_stabilizing_iff`,
  `Papers.arxiv_2106_04969.existsUnique_isARESol_iff`,
  `Papers.arxiv_2106_04969.existsUnique_isARESol_and_stabilizing_iff`:
  repaired necessary and sufficient stabilizability characterizations and the $K_Z = 0$ analysis.

## Source correspondence

- Section 2.2 (`\ref{DRE}`, `\ref{DRE_TI_gae}`, `\ref{notation}`, Definition `\ref{def:det-stab}`,
  Theorem `\ref{thm_ric}` (1)–(3) repaired, Remark following Theorem `\ref{thm_ric}`) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.

## Formalization Notes

- **Theorem `\ref{thm_ric}` (1)–(2) (`arXiv:2106.04969v1`, Section 2.2)**:
  Part (1) omits the stabilizing condition $|F(K^\infty, \Lambda^\infty, K_Z^\infty)| < 1$ on the
  limit: when $K_Z^\infty = 0$ and $|\Lambda^\infty - a| > 1$ with
  $\Lambda^\infty + c - a \neq 0$, the zero-initialized DRE satisfies $K_t^o = 0$ for all $t$
  and converges to the non-stabilizing ARE solution $K^\infty = 0$ even though stabilizability
  fails. Part (2) states unique existence of a stabilizing ARE solution if and only if
  stabilizable, whereas in the same regime ($K_Z^\infty = 0$, $|\Lambda^\infty - a| > 1$,
  $\Lambda^\infty + c - a \neq 0$) a unique positive stabilizing ARE solution exists alongside
  $K^\infty = 0$; uniqueness holds when formulated over all nonnegative ARE solutions (or
  together with stability of every ARE solution).
-/

@[expose] public section

namespace Papers.arxiv_2106_04969

open scoped Topology

/-! ### 1. Global DRE convergence and unique stabilizing ARE solution -/

section RiccatiConvergence

private theorem isARESol_kZ_zero_of_abs_lt_one {a c kW lam K : ℝ} (hkW : 0 < kW)
    (hlam : |lam - a| < 1) : isARESol a c kW lam 0 K ↔ K = 0 := by
  rw [isARESol_iff_poly hkW le_rfl]
  have hsq : (lam - a) ^ 2 < 1 := by
    have h1 : |lam - a| ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hlam (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  have hcoeff : 0 < kW * (1 - (lam - a) ^ 2) := mul_pos hkW (sub_pos.mpr hsq)
  constructor
  · rintro ⟨hK, hpoly⟩
    have hfac : (obsMatrixC a c lam ^ 2 * K + kW * (1 - (lam - a) ^ 2)) * K = 0 := by
      calc (obsMatrixC a c lam ^ 2 * K + kW * (1 - (lam - a) ^ 2)) * K
          = obsMatrixC a c lam ^ 2 * K ^ 2 -
              (kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * 0) * K - kW * 0 := by ring
        _ = 0 := hpoly
    rcases mul_eq_zero.mp hfac with hpos | rfl
    · have h0 : 0 ≤ obsMatrixC a c lam ^ 2 * K := by positivity
      linarith
    · rfl
  · rintro rfl
    refine ⟨le_rfl, ?_⟩
    ring

private theorem tendsto_tiDreSeq_kZ_zero_of_abs_lt_one {a c kW K₀ lam : ℝ} (hkW : 0 < kW)
    (hK₀ : 0 ≤ K₀) (hlam : |lam - a| < 1) :
    Filter.Tendsto (tiDreSeq a c kW K₀ lam 0) Filter.atTop (𝓝 0) := by
  have hsq : (lam - a) ^ 2 < 1 := by
    have h1 : |lam - a| ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hlam (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  have hbound : ∀ k, tiDreSeq a c kW K₀ lam 0 k ≤ ((lam - a) ^ 2) ^ k * K₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hKk : 0 ≤ tiDreSeq a c kW K₀ lam 0 k :=
          tiDreSeq_nonneg hkW hK₀ le_rfl k
        have hR : ctrlR kW 0 ≠ 0 := (ctrlR_pos hkW le_rfl).ne'
        have hI : 0 < innovVar a c kW (tiDreSeq a c kW K₀ lam 0 k) lam 0 :=
          innovVar_pos hkW hKk le_rfl
        have hstep :
            dreStep a c kW (tiDreSeq a c kW K₀ lam 0 k) lam 0 ≤
              (lam - a) ^ 2 * tiDreSeq a c kW K₀ lam 0 k := by
          rw [dreStep_eq_reduced hR hI.ne']
          have hA : ctrlAStar a c kW lam 0 = a - lam := by
            simp only [ctrlAStar_apply, ctrlR_apply, obsMatrixC_apply, zero_add,
              div_self hkW.ne', one_mul]
            ring
          rw [hA, ctrlR_apply, zero_add, mul_zero, zero_div, add_zero]
          have hdiv :
              (a - lam) ^ 2 * kW * tiDreSeq a c kW K₀ lam 0 k /
                  innovVar a c kW (tiDreSeq a c kW K₀ lam 0 k) lam 0 ≤
                (a - lam) ^ 2 * kW * tiDreSeq a c kW K₀ lam 0 k / kW :=
            div_le_div_of_nonneg_left (by positivity) hkW (kW_le_innovVar hKk le_rfl)
          have hcancel :
              (a - lam) ^ 2 * kW * tiDreSeq a c kW K₀ lam 0 k / kW =
                (lam - a) ^ 2 * tiDreSeq a c kW K₀ lam 0 k := by
            field_simp [hkW.ne']
            ring
          linarith
        rw [tiDreSeq_succ]
        calc dreStep a c kW (tiDreSeq a c kW K₀ lam 0 k) lam 0
            ≤ (lam - a) ^ 2 * tiDreSeq a c kW K₀ lam 0 k := hstep
          _ ≤ (lam - a) ^ 2 * (((lam - a) ^ 2) ^ k * K₀) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = ((lam - a) ^ 2) ^ (k + 1) * K₀ := by ring
  have htend :
      Filter.Tendsto (fun k ↦ ((lam - a) ^ 2) ^ k * K₀) Filter.atTop (𝓝 (0 * K₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq).mul_const K₀
  rw [zero_mul] at htend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun k ↦ tiDreSeq_nonneg hkW hK₀ le_rfl k) hbound

private theorem dreStep_eq_of_obsMatrixC_zero {a c kW lam kZ K : ℝ} (hkW : 0 < kW)
    (hkZ : 0 ≤ kZ) (hC : obsMatrixC a c lam = 0) :
    dreStep a c kW K lam kZ = c ^ 2 * K + kW * kZ / (kZ + kW) := by
  have hC' : lam + c - a = 0 := by simpa only [obsMatrixC_apply] using hC
  have hR : kZ + kW ≠ 0 := (ctrlR_pos hkW hkZ).ne'
  have hI : innovVar a c kW K lam kZ = kZ + kW := by
    simp only [innovVar_apply, hC']
    ring
  rw [dreStep_apply, hC', hI]
  field_simp [hR]
  ring

private theorem isARESol_iff_of_obsMatrixC_zero {a c kW lam kZ K : ℝ} (hkW : 0 < kW)
    (hkZ : 0 < kZ) (hc : |c| < 1) (hC : obsMatrixC a c lam = 0) :
    isARESol a c kW lam kZ K ↔ K = kW * kZ / ((1 - c ^ 2) * (kZ + kW)) := by
  have hcsq : c ^ 2 < 1 := by
    have h1 : |c| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  have hc1 : 1 - c ^ 2 ≠ 0 := (sub_pos.mpr hcsq).ne'
  have hR : kZ + kW ≠ 0 := (ctrlR_pos hkW hkZ.le).ne'
  have hKpos : 0 < kW * kZ / ((1 - c ^ 2) * (kZ + kW)) :=
    div_pos (mul_pos hkW hkZ) (mul_pos (sub_pos.mpr hcsq) (ctrlR_pos hkW hkZ.le))
  rw [isARESol_iff, dreStep_eq_of_obsMatrixC_zero hkW hkZ.le hC]
  constructor
  · rintro ⟨_, hfix⟩
    have hfix' : kW * kZ = K * (1 - c ^ 2) * (kZ + kW) := by
      field_simp [hR] at hfix
      linarith
    field_simp [hc1, hR]
    linarith
  · rintro rfl
    refine ⟨hKpos.le, ?_⟩
    field_simp [hc1, hR]
    ring

private theorem tendsto_tiDreSeq_of_obsMatrixC_zero {a c kW K₀ lam kZ : ℝ} (hkW : 0 < kW)
    (hkZ : 0 < kZ) (hc : |c| < 1) (hC : obsMatrixC a c lam = 0) :
    Filter.Tendsto (tiDreSeq a c kW K₀ lam kZ) Filter.atTop
      (𝓝 (kW * kZ / ((1 - c ^ 2) * (kZ + kW)))) := by
  set Kinf := kW * kZ / ((1 - c ^ 2) * (kZ + kW))
  have hARE : isARESol a c kW lam kZ Kinf :=
    (isARESol_iff_of_obsMatrixC_zero hkW hkZ hc hC).mpr rfl
  have hdiff : ∀ k, tiDreSeq a c kW K₀ lam kZ k - Kinf = (c ^ 2) ^ k * (K₀ - Kinf) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [tiDreSeq_succ, dreStep_eq_of_obsMatrixC_zero hkW hkZ.le hC]
        have hfix : c ^ 2 * Kinf + kW * kZ / (kZ + kW) = Kinf := by
          have h := hARE.2
          rwa [dreStep_eq_of_obsMatrixC_zero hkW hkZ.le hC] at h
        calc c ^ 2 * tiDreSeq a c kW K₀ lam kZ k + kW * kZ / (kZ + kW) - Kinf
            = c ^ 2 * (tiDreSeq a c kW K₀ lam kZ k - Kinf) := by linarith
          _ = c ^ 2 * ((c ^ 2) ^ k * (K₀ - Kinf)) := by rw [ih]
          _ = (c ^ 2) ^ (k + 1) * (K₀ - Kinf) := by ring
  have hcsq : c ^ 2 < 1 := by
    have h1 : |c| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  have htend0 :
      Filter.Tendsto (fun k ↦ Kinf + (c ^ 2) ^ k * (K₀ - Kinf)) Filter.atTop
        (𝓝 (Kinf + 0 * (K₀ - Kinf))) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hcsq).mul_const (K₀ - Kinf))
  rw [zero_mul, add_zero] at htend0
  refine htend0.congr (fun k ↦ ?_)
  linarith [hdiff k]

private noncomputable def posRootARE (a c kW lam kZ : ℝ) : ℝ :=
  let C := obsMatrixC a c lam
  let b := kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * kZ
  let disc := b ^ 2 + 4 * C ^ 2 * (kW * kZ)
  (b + √disc) / (2 * C ^ 2)

private theorem posRootARE_pos {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 < kZ)
    (hC : obsMatrixC a c lam ≠ 0) : 0 < posRootARE a c kW lam kZ := by
  dsimp [posRootARE]
  set C := obsMatrixC a c lam
  set b := kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * kZ
  set disc := b ^ 2 + 4 * C ^ 2 * (kW * kZ)
  have hC2 : 0 < C ^ 2 := sq_pos_iff.mpr hC
  have h4 : 0 < 4 * C ^ 2 * (kW * kZ) :=
    mul_pos (mul_pos (by norm_num) hC2) (mul_pos hkW hkZ)
  have hdisc : b ^ 2 < disc := lt_add_of_pos_right _ h4
  have habs : |b| < √disc := by
    rw [← Real.sqrt_sq_eq_abs b]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hnum : 0 < b + √disc := by linarith [(abs_lt.mp habs).1]
  exact div_pos hnum (mul_pos (by norm_num) hC2)

private theorem isARESol_iff_posRootARE {a c kW lam kZ K : ℝ} (hkW : 0 < kW) (hkZ : 0 < kZ)
    (hC : obsMatrixC a c lam ≠ 0) :
    isARESol a c kW lam kZ K ↔ K = posRootARE a c kW lam kZ := by
  set C := obsMatrixC a c lam
  set b := kW * ((lam - a) ^ 2 - 1) + (c ^ 2 - 1) * kZ
  set disc := b ^ 2 + 4 * C ^ 2 * (kW * kZ)
  set Kpos := posRootARE a c kW lam kZ
  set Kneg := (b - √disc) / (2 * C ^ 2)
  have hC2 : 0 < C ^ 2 := sq_pos_iff.mpr hC
  have h4 : 0 < 4 * C ^ 2 * (kW * kZ) :=
    mul_pos (mul_pos (by norm_num) hC2) (mul_pos hkW hkZ)
  have hdisc : b ^ 2 < disc := lt_add_of_pos_right _ h4
  have hdisc_nonneg : 0 ≤ disc := by positivity
  have habs : |b| < √disc := by
    rw [← Real.sqrt_sq_eq_abs b]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hKneg : Kneg < 0 := by
    have hnum : b - √disc < 0 := by linarith [(abs_lt.mp habs).2]
    exact div_neg_of_neg_of_pos hnum (mul_pos (by norm_num) hC2)
  have hKpos : 0 < Kpos := posRootARE_pos hkW hkZ hC
  have hfac : ∀ X : ℝ,
      C ^ 2 * X ^ 2 - b * X - kW * kZ = C ^ 2 * (X - Kpos) * (X - Kneg) := by
    intro X
    have hKpos_def : Kpos = (b + √disc) / (2 * C ^ 2) := rfl
    have hKneg_def : Kneg = (b - √disc) / (2 * C ^ 2) := rfl
    have hsq : √disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
    rw [hKpos_def, hKneg_def]
    field_simp [hC]
    calc C ^ 2 * (X * (C ^ 2 * X - b) - kW * kZ) * 2 ^ 2
        = 4 * C ^ 4 * X ^ 2 - 4 * C ^ 2 * b * X + b ^ 2 -
            (b ^ 2 + 4 * C ^ 2 * (kW * kZ)) := by ring
      _ = 4 * C ^ 4 * X ^ 2 - 4 * C ^ 2 * b * X + b ^ 2 - √disc ^ 2 := by rw [hsq]
      _ = (C ^ 2 * X * 2 - (b + √disc)) * (C ^ 2 * X * 2 - (b - √disc)) := by ring
  rw [isARESol_iff_poly hkW hkZ.le]
  constructor
  · rintro ⟨hK, hpoly⟩
    have hpoly' : C ^ 2 * K ^ 2 - b * K - kW * kZ = 0 := hpoly
    rw [hfac K] at hpoly'
    rcases mul_eq_zero.mp hpoly' with h1 | h2
    · rcases mul_eq_zero.mp h1 with hC0 | hK0
      · exact absurd hC0 hC2.ne'
      · linarith
    · linarith
  · rintro rfl
    refine ⟨hKpos.le, ?_⟩
    change C ^ 2 * Kpos ^ 2 - b * Kpos - kW * kZ = 0
    rw [hfac Kpos]
    ring

private theorem tendsto_tiDreSeq_of_posRootARE {a c kW K₀ lam kZ : ℝ} (hkW : 0 < kW)
    (hkZ : 0 < kZ) (hK₀ : 0 ≤ K₀) (hC : obsMatrixC a c lam ≠ 0) :
    Filter.Tendsto (tiDreSeq a c kW K₀ lam kZ) Filter.atTop
      (𝓝 (posRootARE a c kW lam kZ)) := by
  set Kinf := posRootARE a c kW lam kZ
  have hKinf : 0 < Kinf := posRootARE_pos hkW hkZ hC
  have hARE : isARESol a c kW lam kZ Kinf :=
    (isARESol_iff_posRootARE hkW hkZ hC).mpr rfl
  set ρ := 1 - (kW * kZ / ctrlR kW kZ) / Kinf
  have hR : 0 < ctrlR kW kZ := ctrlR_pos hkW hkZ.le
  have hρ_lt : ρ < 1 :=
    sub_lt_self 1 (div_pos (div_pos (mul_pos hkW hkZ) hR) hKinf)
  have hρ_nonneg : 0 ≤ ρ :=
    le_trans (abs_nonneg _) (abs_errCoeff_mul_le_of_isARESol hkW hkZ hK₀ hKinf hARE)
  have hbound : ∀ k, |tiDreSeq a c kW K₀ lam kZ k - Kinf| ≤ ρ ^ k * |K₀ - Kinf| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hKk : 0 ≤ tiDreSeq a c kW K₀ lam kZ k :=
          tiDreSeq_nonneg hkW hK₀ hkZ.le k
        have hIK : innovVar a c kW (tiDreSeq a c kW K₀ lam kZ k) lam kZ ≠ 0 :=
          (innovVar_pos hkW hKk hkZ.le).ne'
        have hIinf : innovVar a c kW Kinf lam kZ ≠ 0 :=
          (innovVar_pos hkW hKinf.le hkZ.le).ne'
        have hstep :
            tiDreSeq a c kW K₀ lam kZ (k + 1) - Kinf =
              errCoeff a c kW (tiDreSeq a c kW K₀ lam kZ k) lam kZ *
                errCoeff a c kW Kinf lam kZ * (tiDreSeq a c kW K₀ lam kZ k - Kinf) := by
          rw [tiDreSeq_succ]
          conv_lhs => rhs; rw [← hARE.2]
          exact dreStep_sub_dreStep hR.ne' hIK hIinf
        have hmul := abs_errCoeff_mul_le_of_isARESol hkW hkZ hKk hKinf hARE
        calc |tiDreSeq a c kW K₀ lam kZ (k + 1) - Kinf|
            = |errCoeff a c kW (tiDreSeq a c kW K₀ lam kZ k) lam kZ *
                errCoeff a c kW Kinf lam kZ| * |tiDreSeq a c kW K₀ lam kZ k - Kinf| := by
              rw [hstep, abs_mul]
          _ ≤ ρ * |tiDreSeq a c kW K₀ lam kZ k - Kinf| :=
              mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
          _ ≤ ρ * (ρ ^ k * |K₀ - Kinf|) := mul_le_mul_of_nonneg_left ih hρ_nonneg
          _ = ρ ^ (k + 1) * |K₀ - Kinf| := by ring
  have htend0 :
      Filter.Tendsto (fun k ↦ ρ ^ k * |K₀ - Kinf|) Filter.atTop (𝓝 (0 * |K₀ - Kinf|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const _
  rw [zero_mul] at htend0
  have habs_tend :
      Filter.Tendsto (fun k ↦ |tiDreSeq a c kW K₀ lam kZ k - Kinf|) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun k ↦ abs_nonneg _) hbound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)

/-- Under detectability and stabilizability, the generalized algebraic Riccati equation has a
unique nonnegative solution, and that solution is stabilizing. -/
theorem existsUnique_isARESol_of_isDetectable_of_isStabilizable {a c kW lam kZ : ℝ}
    (hkW : 0 < kW) (hkZ : 0 ≤ kZ) (hdet : IsDetectable a c lam)
    (hstab : IsStabilizable a c kW lam kZ) :
    (∃! Kinf, isARESol a c kW lam kZ Kinf) ∧
      ∀ Kinf, isARESol a c kW lam kZ Kinf → isStabilizingARE a c kW lam kZ Kinf := by
  rcases hkZ.eq_or_lt with rfl | hkZ_pos
  · have hlam : |lam - a| < 1 := by
      rcases (isStabilizable_iff hkW le_rfl).mp hstab with hlt | hlam
      · exact absurd hlt (lt_irrefl _)
      · exact hlam
    refine ⟨⟨0, (isARESol_kZ_zero_of_abs_lt_one hkW hlam).mpr rfl,
      fun K hK ↦ (isARESol_kZ_zero_of_abs_lt_one hkW hlam).mp hK⟩, fun K hK ↦ ?_⟩
    have hK0 : K = 0 := (isARESol_kZ_zero_of_abs_lt_one hkW hlam).mp hK
    subst hK0
    refine ⟨hK, ?_⟩
    rwa [errCoeff_zero_kZ_zero hkW, abs_sub_comm]
  · by_cases hC : obsMatrixC a c lam = 0
    · have hc : |c| < 1 := by
        rcases isDetectable_iff.mp hdet with hne | hc
        · exact absurd hC hne
        · exact hc
      set Kinf := kW * kZ / ((1 - c ^ 2) * (kZ + kW))
      have hcsq : c ^ 2 < 1 := by
        have h1 : |c| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
        simpa [sq_abs] using h1
      have hKpos : 0 < Kinf :=
        div_pos (mul_pos hkW hkZ_pos) (mul_pos (sub_pos.mpr hcsq) (ctrlR_pos hkW hkZ_pos.le))
      refine ⟨⟨Kinf, (isARESol_iff_of_obsMatrixC_zero hkW hkZ_pos hc hC).mpr rfl,
        fun K hK ↦ (isARESol_iff_of_obsMatrixC_zero hkW hkZ_pos hc hC).mp hK⟩, fun K hK ↦ ?_⟩
      have hKe : K = Kinf := (isARESol_iff_of_obsMatrixC_zero hkW hkZ_pos hc hC).mp hK
      subst hKe
      exact ⟨hK, abs_errCoeff_lt_one_of_isARESol_of_pos hkW hkZ_pos hKpos hK⟩
    · set Kinf := posRootARE a c kW lam kZ
      have hKpos : 0 < Kinf := posRootARE_pos hkW hkZ_pos hC
      refine ⟨⟨Kinf, (isARESol_iff_posRootARE hkW hkZ_pos hC).mpr rfl,
        fun K hK ↦ (isARESol_iff_posRootARE hkW hkZ_pos hC).mp hK⟩, fun K hK ↦ ?_⟩
      have hKe : K = Kinf := (isARESol_iff_posRootARE hkW hkZ_pos hC).mp hK
      subst hKe
      exact ⟨hK, abs_errCoeff_lt_one_of_isARESol_of_pos hkW hkZ_pos hKpos hK⟩

/-- Under detectability and stabilizability, the time-invariant DRE sequence converges from any
nonnegative initial covariance $K_0 \ge 0$ to any nonnegative ARE solution. -/
theorem tendsto_tiDreSeq_of_isDetectable_of_isStabilizable {a c kW lam kZ K₀ Kinf : ℝ}
    (hkW : 0 < kW) (hkZ : 0 ≤ kZ) (hK₀ : 0 ≤ K₀) (hdet : IsDetectable a c lam)
    (hstab : IsStabilizable a c kW lam kZ) (hARE : isARESol a c kW lam kZ Kinf) :
    Filter.Tendsto (tiDreSeq a c kW K₀ lam kZ) Filter.atTop (𝓝 Kinf) := by
  rcases hkZ.eq_or_lt with rfl | hkZ_pos
  · have hlam : |lam - a| < 1 := by
      rcases (isStabilizable_iff hkW le_rfl).mp hstab with hlt | hlam
      · exact absurd hlt (lt_irrefl _)
      · exact hlam
    have hK0 : Kinf = 0 := (isARESol_kZ_zero_of_abs_lt_one hkW hlam).mp hARE
    rw [hK0]
    exact tendsto_tiDreSeq_kZ_zero_of_abs_lt_one hkW hK₀ hlam
  · by_cases hC : obsMatrixC a c lam = 0
    · have hc : |c| < 1 := by
        rcases isDetectable_iff.mp hdet with hne | hc
        · exact absurd hC hne
        · exact hc
      have hKeq : Kinf = kW * kZ / ((1 - c ^ 2) * (kZ + kW)) :=
        (isARESol_iff_of_obsMatrixC_zero hkW hkZ_pos hc hC).mp hARE
      rw [hKeq]
      exact tendsto_tiDreSeq_of_obsMatrixC_zero hkW hkZ_pos hc hC
    · have hKeq : Kinf = posRootARE a c kW lam kZ :=
        (isARESol_iff_posRootARE hkW hkZ_pos hC).mp hARE
      rw [hKeq]
      exact tendsto_tiDreSeq_of_posRootARE hkW hkZ_pos hK₀ hC

/-- Existence of a unique nonnegative stabilizing ARE solution to which the time-invariant DRE
sequence converges from every nonnegative initial covariance $K_0 \ge 0$. -/
theorem existsUnique_stabilizingARE_tendsto_of_isDetectable_of_isStabilizable
    {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ) (hdet : IsDetectable a c lam)
    (hstab : IsStabilizable a c kW lam kZ) :
    ∃ Kinf, isStabilizingARE a c kW lam kZ Kinf ∧
      (∀ K, isARESol a c kW lam kZ K → K = Kinf) ∧
      ∀ K₀, 0 ≤ K₀ → Filter.Tendsto (tiDreSeq a c kW K₀ lam kZ) Filter.atTop (𝓝 Kinf) := by
  obtain ⟨⟨Kinf, hARE, huniq⟩, hstabARE⟩ :=
    existsUnique_isARESol_of_isDetectable_of_isStabilizable hkW hkZ hdet hstab
  exact ⟨Kinf, hstabARE Kinf hARE, huniq,
    fun K₀ hK₀ ↦ tendsto_tiDreSeq_of_isDetectable_of_isStabilizable hkW hkZ hK₀ hdet hstab hARE⟩

end RiccatiConvergence

/-! ### 2. Repaired stabilizability equivalences and the $K_Z = 0$ boundary -/

section RiccatiEquivalences

/-- For $K_Z = 0$ and $K_W > 0$, $K = 0$ always solves the ARE. -/
theorem isARESol_zero_kZ_zero {a c kW lam : ℝ} (hkW : 0 < kW) :
    isARESol a c kW lam 0 0 := by
  rw [isARESol_iff_poly hkW le_rfl]
  refine ⟨le_rfl, ?_⟩
  ring

/-- For $K_Z = 0$ and $K_W > 0$, the zero-initialized time-invariant DRE vanishes identically. -/
theorem tiDreSeq_zero_kZ_zero {a c kW lam : ℝ} (hkW : 0 < kW) (k : ℕ) :
    tiDreSeq a c kW 0 lam 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [tiDreSeq_succ, ih, dreStep_zero_eq (ctrlR_pos hkW le_rfl).ne']
      ring

/-- For $K_Z = 0$ and $K_W > 0$, the zero ARE solution $K = 0$ is stabilizing if and only if
$|\Lambda - a| < 1$. -/
theorem isStabilizingARE_zero_kZ_zero_iff {a c kW lam : ℝ} (hkW : 0 < kW) :
    isStabilizingARE a c kW lam 0 0 ↔ |lam - a| < 1 := by
  rw [isStabilizingARE_iff, errCoeff_zero_kZ_zero hkW, abs_sub_comm]
  exact and_iff_right (isARESol_zero_kZ_zero hkW)

/-- For $K_Z = 0$ and $K_W > 0$, $K = 0$ is the sole stabilizing nonnegative ARE solution if and
only if $|\Lambda - a| < 1$. -/
theorem isStabilizingARE_kZ_zero_iff_eq_zero {a c kW lam : ℝ} (hkW : 0 < kW) :
    (∀ K, isStabilizingARE a c kW lam 0 K ↔ K = 0) ↔ |lam - a| < 1 := by
  constructor
  · intro h
    exact (isStabilizingARE_zero_kZ_zero_iff hkW).mp ((h 0).mpr rfl)
  · intro hlam K
    constructor
    · intro hstab
      exact (isARESol_kZ_zero_of_abs_lt_one hkW hlam).mp hstab.1
    · rintro rfl
      exact (isStabilizingARE_zero_kZ_zero_iff hkW).mpr hlam

/-- When $K_Z = 0$, $K_W > 0$, detectability holds, and $|\Lambda - a| > 1$, the observation
coefficient $C = \Lambda + c - a$ is nonzero and there exists a positive stabilizing ARE solution
alongside the non-stabilizing solution $K = 0$. -/
theorem exists_pos_isStabilizingARE_of_kZ_zero_of_one_lt_abs {a c kW lam : ℝ} (hkW : 0 < kW)
    (hdet : IsDetectable a c lam) (hlam : 1 < |lam - a|) :
    obsMatrixC a c lam ≠ 0 ∧
      0 < kW * ((lam - a) ^ 2 - 1) / obsMatrixC a c lam ^ 2 ∧
      isStabilizingARE a c kW lam 0 (kW * ((lam - a) ^ 2 - 1) / obsMatrixC a c lam ^ 2) ∧
      isARESol a c kW lam 0 0 ∧
      ¬ isStabilizingARE a c kW lam 0 0 := by
  have hC : obsMatrixC a c lam ≠ 0 := by
    intro hC0
    have hc : |c| < 1 := by
      rcases isDetectable_iff.mp hdet with hne | hc
      · exact absurd hC0 hne
      · exact hc
    have hlam_eq : lam - a = -c := by
      have h0 : lam + c - a = 0 := by simpa only [obsMatrixC_apply] using hC0
      linarith
    rw [hlam_eq, abs_neg] at hlam
    linarith
  have hsq : 1 < (lam - a) ^ 2 := by
    have h1 : 1 ^ 2 < |lam - a| ^ 2 := pow_lt_pow_left₀ hlam zero_le_one (by norm_num)
    simpa [sq_abs] using h1
  set Kpos := kW * ((lam - a) ^ 2 - 1) / obsMatrixC a c lam ^ 2
  have hKpos : 0 < Kpos := div_pos (mul_pos hkW (sub_pos.mpr hsq)) (sq_pos_iff.mpr hC)
  have hARE : isARESol a c kW lam 0 Kpos := by
    rw [isARESol_iff_poly hkW le_rfl]
    refine ⟨hKpos.le, ?_⟩
    dsimp [Kpos]
    field_simp [hC]
    ring
  have hstabPos : isStabilizingARE a c kW lam 0 Kpos :=
    ⟨hARE, abs_errCoeff_lt_one_of_isARESol_of_pos_of_isDetectable hkW le_rfl hKpos hdet hARE⟩
  have hnot0 : ¬ isStabilizingARE a c kW lam 0 0 := by
    rw [isStabilizingARE_zero_kZ_zero_iff hkW]
    linarith
  exact ⟨hC, hKpos, hstabPos, isARESol_zero_kZ_zero hkW, hnot0⟩

/-- Under detectability and unit-circle controllability, the zero-initialized time-invariant DRE
converges to a stabilizing ARE solution if and only if stabilizability holds. -/
theorem tendsto_tiDreSeq_zero_stabilizing_iff {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hucc : IsUnitCircleControllable a c kW lam kZ) :
    (∃ Kinf, isStabilizingARE a c kW lam kZ Kinf ∧
      Filter.Tendsto (tiDreSeq a c kW 0 lam kZ) Filter.atTop (𝓝 Kinf)) ↔
      IsStabilizable a c kW lam kZ := by
  constructor
  · rintro ⟨Kinf, hstabARE, htend⟩
    rcases hkZ.eq_or_lt with rfl | hkZ_pos
    · have htend0 : Filter.Tendsto (tiDreSeq a c kW 0 lam 0) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.congr (fun k ↦ (tiDreSeq_zero_kZ_zero hkW k).symm)
      have hK0 : Kinf = 0 := tendsto_nhds_unique htend htend0
      subst hK0
      have hlam : |lam - a| < 1 := (isStabilizingARE_zero_kZ_zero_iff hkW).mp hstabARE
      exact (isStabilizable_iff hkW le_rfl).mpr (Or.inr hlam)
    · exact (isStabilizable_iff hkW hkZ).mpr (Or.inl hkZ_pos)
  · intro hstab
    obtain ⟨Kinf, hstabARE, _, htend⟩ :=
      existsUnique_stabilizingARE_tendsto_of_isDetectable_of_isStabilizable hkW hkZ hdet hstab
    exact ⟨Kinf, hstabARE, htend 0 le_rfl⟩

/-- Under detectability and unit-circle controllability, there exists a unique nonnegative ARE
solution if and only if stabilizability holds. -/
theorem existsUnique_isARESol_iff {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hucc : IsUnitCircleControllable a c kW lam kZ) :
    (∃! K, isARESol a c kW lam kZ K) ↔ IsStabilizable a c kW lam kZ := by
  constructor
  · intro huniq
    by_contra hnot
    have hkZ0 : kZ = 0 := by
      rcases hkZ.eq_or_lt with rfl | hpos
      · rfl
      · exact absurd ((isStabilizable_iff hkW hkZ).mpr (Or.inl hpos)) hnot
    subst hkZ0
    have hge1 : 1 ≤ |lam - a| := by
      by_contra hlt
      exact hnot ((isStabilizable_iff hkW le_rfl).mpr (Or.inr (lt_of_not_ge hlt)))
    have hne1 : |lam - a| ≠ 1 := by
      rcases (isUnitCircleControllable_iff hkW le_rfl).mp hucc with hlt | hne
      · exact absurd hlt (lt_irrefl _)
      · exact hne
    have hgt1 : 1 < |lam - a| := lt_of_le_of_ne hge1 hne1.symm
    obtain ⟨_, hKpos, hstabPos, h0, _⟩ :=
      exists_pos_isStabilizingARE_of_kZ_zero_of_one_lt_abs hkW hdet hgt1
    obtain ⟨K, _, hKuniq⟩ := huniq
    have h1 := hKuniq 0 h0
    have h2 := hKuniq _ hstabPos.1
    linarith
  · intro hstab
    exact (existsUnique_isARESol_of_isDetectable_of_isStabilizable hkW hkZ hdet hstab).1

/-- Under detectability and unit-circle controllability, there exists a unique nonnegative ARE
solution and every nonnegative ARE solution is stabilizing if and only if stabilizability
holds. -/
theorem existsUnique_isARESol_and_stabilizing_iff {a c kW lam kZ : ℝ} (hkW : 0 < kW)
    (hkZ : 0 ≤ kZ) (hdet : IsDetectable a c lam)
    (hucc : IsUnitCircleControllable a c kW lam kZ) :
    ((∃! K, isARESol a c kW lam kZ K) ∧
      ∀ K, isARESol a c kW lam kZ K → isStabilizingARE a c kW lam kZ K) ↔
      IsStabilizable a c kW lam kZ :=
  ⟨fun ⟨huniq, _⟩ ↦ (existsUnique_isARESol_iff hkW hkZ hdet hucc).mp huniq,
    fun hstab ↦ existsUnique_isARESol_of_isDetectable_of_isStabilizable hkW hkZ hdet hstab⟩

end RiccatiEquivalences

end Papers.arxiv_2106_04969
