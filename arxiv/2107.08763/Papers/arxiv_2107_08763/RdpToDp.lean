module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.Defs
public import PaperLib.InformationTheory.Renyi.DataProcessing

/-!
# RDP-to-DP Conversion and Sequential Composition

This module formalizes the Rényi differential privacy to $(\varepsilon, \delta)$-central
differential privacy conversion (`lem:RDP_DP`) and adaptive sequential composition of RDP
mechanisms for Girgis, Data, and Diggavi, *Renyi Differential Privacy of the Subsampled Shuffle
Model in Distributed Learning* (`arXiv:2107.08763v1`).

## Main declarations

- `Papers.arxiv_2107_08763.rdpToDpEps`, `Papers.arxiv_2107_08763.rdpToDpOptimalEps`,
  `Papers.arxiv_2107_08763.bddBelow_rdpToDpEps_Ioi`,
  `Papers.arxiv_2107_08763.rdpToDpOptimalEps_le`:
  the Balle et al. (2020) / Canonne et al. (2020) conversion objective
  $\varepsilon(\lambda) + \frac{\log(1/\delta) + (\lambda - 1)\log(1 - 1/\lambda) -
  \log \lambda}{\lambda - 1}$, its infimum over $\lambda > 1$, and bounded-below / upper-bound
  properties for $0 < \delta < 1$.
- `Papers.arxiv_2107_08763.isCentralDP_of_isRenyiDP_at`,
  `Papers.arxiv_2107_08763.isCentralDP_of_isRenyiDP`:
  conversion from $(\lambda, \varepsilon(\lambda))$-RDP to $(\varepsilon, \delta)$-DP.
- `Papers.arxiv_2107_08763.seqCompMech`,
  `Papers.arxiv_2107_08763.isDiscreteMarkovKernel_seqCompMech`,
  `Papers.arxiv_2107_08763.isRenyiDP_seqCompMech`:
  adaptive sequential composition of $(\lambda, \varepsilon_1)$-RDP and
  $(\lambda, \varepsilon_2)$-RDP mechanisms into a $(\lambda, \varepsilon_1 + \varepsilon_2)$-RDP
  mechanism.

## Source correspondence

From `arXiv:2107.08763v1`:
- `preliminaries.tex:46-51` (``, Lemma 1): `rdpToDpEps`, `rdpToDpOptimalEps`,
  `bddBelow_rdpToDpEps_Ioi`, `rdpToDpOptimalEps_le`, `isCentralDP_of_isRenyiDP_at`,
  `isCentralDP_of_isRenyiDP`.
- `main_results.tex:10, 64` (adaptive sequential RDP composition invoked in Theorem 3):
  `seqCompMech`, `isDiscreteMarkovKernel_seqCompMech`, `isRenyiDP_seqCompMech`.

## Formalization Notes

- `preliminaries.tex:47` (``): the cited Canonne et al. (2020) / Balle et al.
  (2020) conversion requires $0 < \delta < 1$ when taking the infimum over all $\lambda > 1$
  (for $\delta \ge 1$ and $\varepsilon(\lambda) = 0$, the objective diverges to $-\infty$ as
  $\lambda \to 1^+$; see `not_bddBelow_rdpToDpEps_of_one_le_delta` in `Errata.lean`), so
  `isCentralDP_of_isRenyiDP` includes the standard $\delta < 1$ hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2107_08763

/-! ### 1. RDP-to-DP Conversion -/

section RdpToDp

variable {X Y : Type*}

/-- The $(\varepsilon, \delta)$-DP parameter induced by $(\lambda, \varepsilon_\lambda)$-RDP for
$\lambda > 1$ and $\delta > 0$:
$\varepsilon_\lambda + \frac{\log(1/\delta) + (\lambda - 1)\log(1 - 1/\lambda) - \log \lambda}
{\lambda - 1}$. -/
noncomputable def rdpToDpEps (lam eps_lam delta : ℝ) : ℝ :=
  eps_lam +
    (Real.log (1 / delta) + (lam - 1) * Real.log (1 - 1 / lam) - Real.log lam) / (lam - 1)

/-- Unfolding formula for `rdpToDpEps`. -/
lemma rdpToDpEps_def (lam eps_lam delta : ℝ) :
    rdpToDpEps lam eps_lam delta =
      eps_lam +
        (Real.log (1 / delta) + (lam - 1) * Real.log (1 - 1 / lam) - Real.log lam) / (lam - 1) :=
  rfl

/-- The infimum over $\lambda > 1$ of `rdpToDpEps lam (eps lam) delta`. -/
noncomputable def rdpToDpOptimalEps (eps : ℝ → ℝ) (delta : ℝ) : ℝ :=
  sInf ((fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1)

/-- Unfolding formula for `rdpToDpOptimalEps`. -/
lemma rdpToDpOptimalEps_def (eps : ℝ → ℝ) (delta : ℝ) :
    rdpToDpOptimalEps eps delta =
      sInf ((fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1) :=
  rfl

/-- Algebraic identity for the threshold constant $c = \frac{\lambda}{\lambda - 1} e^\varepsilon$
in the weighted AM-GM proof:
$\frac{1}{\lambda} c^{1 - \lambda} e^{(\lambda - 1)\varepsilon_\lambda} = \delta$ when
$\varepsilon = \mathrm{rdpToDpEps}\,\lambda\,\varepsilon_\lambda\,\delta$. -/
private lemma rdpToDp_threshold_identity {lam eps_lam delta : ℝ} (hlam : 1 < lam)
    (hdelta : 0 < delta) :
    let eps := rdpToDpEps lam eps_lam delta
    let c := (lam / (lam - 1)) * Real.exp eps
    (1 / lam) * c ^ (1 - lam) * Real.exp ((lam - 1) * eps_lam) = delta := by
  intro eps c
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  have hsub : 1 - 1 / lam = (lam - 1) / lam := by
    field_simp [hlam0.ne']
  have hfrac_pos : 0 < (lam - 1) / lam := div_pos hlam1 hlam0
  have heps_mul :
      (lam - 1) * eps =
        (lam - 1) * eps_lam + Real.log (1 / delta) + (lam - 1) * Real.log ((lam - 1) / lam) -
          Real.log lam := by
    dsimp [eps]
    rw [rdpToDpEps_def, hsub, mul_add, mul_div_cancel₀ _ hlam1.ne']
    ring
  have hc_pow :
      c ^ (1 - lam) = ((lam - 1) / lam) ^ (lam - 1) * Real.exp (-(lam - 1) * eps) := by
    dsimp [c]
    rw [Real.mul_rpow (div_nonneg hlam0.le hlam1.le) (Real.exp_nonneg eps),
      ← Real.exp_mul, show eps * (1 - lam) = -(lam - 1) * eps by ring,
      show 1 - lam = -(lam - 1) by ring, Real.rpow_neg (div_nonneg hlam0.le hlam1.le),
      ← Real.inv_rpow (div_nonneg hlam0.le hlam1.le), inv_div]
  have hexp_eq :
      Real.exp (-(lam - 1) * eps) * Real.exp ((lam - 1) * eps_lam) =
        delta * ((lam - 1) / lam) ^ (-(lam - 1)) * lam := by
    rw [← Real.exp_add,
      show -(lam - 1) * eps + (lam - 1) * eps_lam = -((lam - 1) * eps - (lam - 1) * eps_lam) by
        ring,
      heps_mul]
    have harg :
        -((lam - 1) * eps_lam + Real.log (1 / delta) + (lam - 1) * Real.log ((lam - 1) / lam) -
            Real.log lam - (lam - 1) * eps_lam) =
          Real.log delta + Real.log ((lam - 1) / lam) * (-(lam - 1)) + Real.log lam := by
      rw [one_div, Real.log_inv]
      ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_log hdelta, Real.exp_log hlam0,
      ← Real.rpow_def_of_pos hfrac_pos]
  rw [hc_pow]
  calc
    (1 / lam) * (((lam - 1) / lam) ^ (lam - 1) * Real.exp (-(lam - 1) * eps)) *
        Real.exp ((lam - 1) * eps_lam) =
      (1 / lam) * ((lam - 1) / lam) ^ (lam - 1) *
        (Real.exp (-(lam - 1) * eps) * Real.exp ((lam - 1) * eps_lam)) := by ring
    _ = (1 / lam) * ((lam - 1) / lam) ^ (lam - 1) *
          (delta * ((lam - 1) / lam) ^ (-(lam - 1)) * lam) := by rw [hexp_eq]
    _ = delta * ((1 / lam) * lam) *
          (((lam - 1) / lam) ^ (lam - 1) * ((lam - 1) / lam) ^ (-(lam - 1))) := by ring
    _ = delta * 1 * ((lam - 1) / lam) ^ ((lam - 1) + -(lam - 1)) := by
          rw [one_div_mul_cancel hlam0.ne', ← Real.rpow_add hfrac_pos]
    _ = delta := by simp

/-- Scalar weighted AM-GM step: if $0 < p$, $0 < q$, $1 < \lambda$, $0 < \delta$,
and $p^\lambda q^{1 - \lambda} \le \exp((\lambda - 1)\varepsilon_\lambda)$, then
$p \le e^\varepsilon q + \delta$ for
$\varepsilon = \mathrm{rdpToDpEps}\,\lambda\,\varepsilon_\lambda\,\delta$. -/
private lemma rdpToDp_scalar_bound {lam eps_lam delta p q : ℝ} (hlam : 1 < lam)
    (hdelta : 0 < delta) (hp : 0 < p) (hq : 0 < q)
    (hpow : p ^ lam * q ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps_lam)) :
    p ≤ Real.exp (rdpToDpEps lam eps_lam delta) * q + delta := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  set eps := rdpToDpEps lam eps_lam delta
  set c := (lam / (lam - 1)) * Real.exp eps
  have hc_pos : 0 < c := mul_pos (div_pos hlam0 hlam1) (Real.exp_pos eps)
  have hcq_pos : 0 < c * q := mul_pos hc_pos hq
  set w₁ : ℝ := 1 / lam
  set w₂ : ℝ := 1 - 1 / lam
  have hw₁ : 0 ≤ w₁ := div_nonneg zero_le_one hlam0.le
  have hw₂ : 0 ≤ w₂ := sub_nonneg.mpr ((div_le_one hlam0).mpr hlam.le)
  have hw_sum : w₁ + w₂ = 1 := add_sub_cancel (1 / lam) 1
  set A : ℝ := p ^ lam * (c * q) ^ (1 - lam)
  set B : ℝ := c * q
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hp.le lam) (Real.rpow_nonneg hcq_pos.le _)
  have hB_nn : 0 ≤ B := hcq_pos.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hA_nn hB_nn hw_sum
  have hp_eq : A ^ w₁ * B ^ w₂ = p := by
    dsimp [A, B, w₁, w₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hp.le lam) (Real.rpow_nonneg hcq_pos.le _),
      ← Real.rpow_mul hp.le, mul_one_div_cancel hlam0.ne', Real.rpow_one,
      ← Real.rpow_mul hcq_pos.le, mul_assoc, ← Real.rpow_add hcq_pos]
    have hexp0 : (1 - lam) * (1 / lam) + (1 - 1 / lam) = 0 := by
      field_simp [hlam0.ne']
      ring
    rw [hexp0, Real.rpow_zero, mul_one]
  have hA_le : A ≤ c ^ (1 - lam) * Real.exp ((lam - 1) * eps_lam) := by
    dsimp [A]
    rw [Real.mul_rpow hc_pos.le hq.le]
    have hrearr : p ^ lam * (c ^ (1 - lam) * q ^ (1 - lam)) =
        c ^ (1 - lam) * (p ^ lam * q ^ (1 - lam)) := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc_pos.le _)
  have hw₁A : w₁ * A ≤ delta := by
    calc
      w₁ * A ≤ w₁ * (c ^ (1 - lam) * Real.exp ((lam - 1) * eps_lam)) :=
        mul_le_mul_of_nonneg_left hA_le hw₁
      _ = (1 / lam) * c ^ (1 - lam) * Real.exp ((lam - 1) * eps_lam) := by
        dsimp [w₁]; ring
      _ = delta := rdpToDp_threshold_identity hlam hdelta
  have hw₂B : w₂ * B = Real.exp eps * q := by
    dsimp [w₂, B, c]
    have h1 : 1 - 1 / lam = (lam - 1) / lam := by field_simp [hlam0.ne']
    rw [h1]
    field_simp [hlam0.ne', hlam1.ne']
  linarith [hp_eq ▸ hgm]

/-- In the standard approximate-DP regime $0 < \delta < 1$ with nonnegative RDP curve
$0 \le \varepsilon(\lambda)$ for $\lambda > 1$, the conversion objective image
`(fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1` is bounded below by
$\log(1 - \delta)$. -/
lemma bddBelow_rdpToDpEps_Ioi {eps : ℝ → ℝ} {delta : ℝ} (hdelta : 0 < delta)
    (hdelta1 : delta < 1) (heps : ∀ lam : ℝ, 1 < lam → 0 ≤ eps lam) :
    BddBelow ((fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1) := by
  refine ⟨Real.log (1 - delta), ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  have h1d : 0 < 1 - delta := sub_pos.mpr hdelta1
  have hpow : (1 : ℝ) ^ lam * (1 : ℝ) ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps lam) := by
    simp only [Real.one_rpow, mul_one]
    exact Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hlam.le) (heps lam hlam))
  have hsc := rdpToDp_scalar_bound hlam hdelta zero_lt_one zero_lt_one hpow
  rw [Real.log_le_iff_le_exp h1d]
  linarith

/-- For $0 < \delta < 1$, $1 < \lambda$, and nonnegative RDP curve $0 \le \varepsilon(\mu)$
($\mu > 1$), `rdpToDpOptimalEps eps delta` is at most the single-order bound
`rdpToDpEps lam (eps lam) delta`. -/
lemma rdpToDpOptimalEps_le {eps : ℝ → ℝ} {delta lam : ℝ} (hlam : 1 < lam)
    (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (heps : ∀ μ : ℝ, 1 < μ → 0 ≤ eps μ) :
    rdpToDpOptimalEps eps delta ≤ rdpToDpEps lam (eps lam) delta :=
  csInf_le (bddBelow_rdpToDpEps_Ioi hdelta hdelta1 heps) ⟨lam, hlam, rfl⟩

/-- RDP-to-DP conversion at a fixed order $\lambda > 1$: if a discrete Markov kernel
`M : (Fin n → X) → Y → ℝ` satisfies `isRenyiDP hM lam eps_lam` for `1 < lam`, then for every
`0 < delta`, `M` satisfies `isCentralDP M (rdpToDpEps lam eps_lam delta) delta`. -/
theorem isCentralDP_of_isRenyiDP_at [Fintype Y] {n : ℕ}
    {M : (Fin n → X) → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    {lam eps_lam delta : ℝ} (hlam : 1 < lam) (hdelta : 0 < delta)
    (hRdp : isRenyiDP hM lam eps_lam) :
    isCentralDP M (rdpToDpEps lam eps_lam delta) delta := by
  classical
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  rw [isCentralDP_iff]
  intro D D' hAdj S
  set p : ℝ := ∑ y ∈ S, M D y
  set q : ℝ := ∑ y ∈ S, M D' y
  have hp_nn : 0 ≤ p := (hM D).sum_finset_nonneg S
  have hq_nn : 0 ≤ q := (hM D').sum_finset_nonneg S
  change p ≤ Real.exp (rdpToDpEps lam eps_lam delta) * q + delta
  let g : Y → Bool := fun y ↦ decide (y ∈ S)
  have hg_meas : Measurable g := measurable_of_countable g
  have hdpi :
      ((renyiDiv (ENNReal.ofReal lam) ((hM.toMeasure D).map g)
        ((hM.toMeasure D').map g) : ℝ≥0∞) : EReal) ≤ (eps_lam : EReal) :=
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (renyiDiv_map_le (ENNReal.ofReal lam) hg_meas)).trans (hRdp hAdj)
  have htrue_eq : ∀ (E : Fin n → X),
      ((hM.toMeasure E).map g) {true} = ENNReal.ofReal (∑ y ∈ S, M E y) := by
    intro E
    rw [Measure.map_apply hg_meas (measurableSet_singleton true)]
    have hpre : g ⁻¹' {true} = (S : Set Y) := by
      ext y
      simp [g]
    rw [hpre, hM.toMeasure_apply, (hM E).toPMF.toMeasure_apply_finset,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hM.nonneg E y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [(hM E).toPMF_apply]
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hq0' : q = 0 := hq0.symm
    have h_ac : (hM.toMeasure D).map g ≪ (hM.toMeasure D').map g := by
      by_contra hnot_ac
      rw [renyiDiv_ofReal hlam0 hlam.ne',
        hellingerIntegral_of_one_lt_of_not_ac hlam hnot_ac,
        ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hlam1),
        EReal.toENNReal_top, EReal.coe_ennreal_top, top_le_iff] at hdpi
      exact EReal.coe_ne_top eps_lam hdpi
    have hnu_zero : ((hM.toMeasure D').map g) {true} = 0 := by
      rw [htrue_eq D']
      change ENNReal.ofReal q = 0
      simp [hq0']
    have hmu_zero : ((hM.toMeasure D).map g) {true} = 0 := h_ac hnu_zero
    rw [htrue_eq D] at hmu_zero
    change ENNReal.ofReal p = 0 at hmu_zero
    have hp0 : p = 0 := le_antisymm ((ENNReal.ofReal_eq_zero).mp hmu_zero) hp_nn
    rw [hp0, hq0', mul_zero, zero_add]
    exact hdelta.le
  · rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · rw [← hp0]
      linarith [mul_pos (Real.exp_pos (rdpToDpEps lam eps_lam delta)) hq_pos]
    · have hpq_pos : 0 < p ^ lam * q ^ (1 - lam) :=
        mul_pos (Real.rpow_pos_of_pos hp_pos lam) (Real.rpow_pos_of_pos hq_pos _)
      have hH_ge :
          ENNReal.ofReal (p ^ lam * q ^ (1 - lam)) ≤
            hellingerIntegral lam ((hM.toMeasure D).map g) ((hM.toMeasure D').map g) := by
        rw [hellingerIntegral_fintype_of_one_lt _ hlam]
        split_ifs with hdom
        · have htrue_mem : true ∈ Finset.univ.filter
              (fun b : Bool ↦ 0 < ((hM.toMeasure D').map g) {b}) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_eq D']
            exact ENNReal.ofReal_pos.mpr hq_pos
          have hterm_le :
              ((hM.toMeasure D).map g) {true} ^ lam * ((hM.toMeasure D').map g) {true} ^ (1 - lam) ≤
                ∑ b ∈ Finset.univ.filter (fun b : Bool ↦ 0 < ((hM.toMeasure D').map g) {b}),
                  ((hM.toMeasure D).map g) {b} ^ lam * ((hM.toMeasure D').map g) {b} ^ (1 - lam) :=
            Finset.single_le_sum
              (f := fun b : Bool ↦
                ((hM.toMeasure D).map g) {b} ^ lam * ((hM.toMeasure D').map g) {b} ^ (1 - lam))
              (fun _ _ ↦ by positivity) htrue_mem
          refine le_trans ?_ hterm_le
          rw [htrue_eq D, htrue_eq D']
          change ENNReal.ofReal (p ^ lam * q ^ (1 - lam)) ≤
            ENNReal.ofReal p ^ lam * ENNReal.ofReal q ^ (1 - lam)
          rw [ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_rpow_of_pos hq_pos,
            ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le lam)]
        · exact le_top
      have hpow_le : p ^ lam * q ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps_lam) := by
        rw [renyiDiv_ofReal hlam0 hlam.ne'] at hdpi
        have hlog_nn :
            0 ≤ ENNReal.log
              (hellingerIntegral lam ((hM.toMeasure D).map g) ((hM.toMeasure D').map g)) :=
          ENNReal.zero_le_log_iff.mpr (one_le_hellingerIntegral hlam)
        have hprod_nn :
            0 ≤ (((lam - 1)⁻¹ : ℝ) : EReal) *
              ENNReal.log
                (hellingerIntegral lam ((hM.toMeasure D).map g) ((hM.toMeasure D').map g)) :=
          mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr hlam1.le)) hlog_nn
        have hprod_le :
            (((lam - 1)⁻¹ : ℝ) : EReal) *
              ENNReal.log
                (hellingerIntegral lam ((hM.toMeasure D).map g) ((hM.toMeasure D').map g)) ≤
              ((eps_lam : ℝ) : EReal) := by
          rwa [EReal.coe_toENNReal hprod_nn] at hdpi
        have hmul_le := mul_le_mul_of_nonneg_left hprod_le (EReal.coe_nonneg.mpr hlam1.le)
        rw [← mul_assoc] at hmul_le
        have hcoeff : ((lam - 1 : ℝ) : EReal) * (((lam - 1)⁻¹ : ℝ) : EReal) = 1 := by
          rw [← EReal.coe_mul, mul_inv_cancel₀ hlam1.ne', EReal.coe_one]
        rw [hcoeff, one_mul, ← EReal.coe_mul] at hmul_le
        have hlog_mono :
            ENNReal.log (ENNReal.ofReal (p ^ lam * q ^ (1 - lam))) ≤
              ENNReal.log
                (hellingerIntegral lam ((hM.toMeasure D).map g) ((hM.toMeasure D').map g)) :=
          ENNReal.log_monotone hH_ge
        have hlog_real := le_trans hlog_mono hmul_le
        rw [ENNReal.log_ofReal_of_pos hpq_pos] at hlog_real
        exact (Real.log_le_iff_le_exp hpq_pos).mp (EReal.coe_le_coe_iff.mp hlog_real)
      exact rdpToDp_scalar_bound hlam hdelta hp_pos hq_pos hpow_le

/-- Optimal RDP-to-DP conversion over all orders $\lambda > 1$: if `M` satisfies
`isRenyiDP hM lam (eps lam)` for all `lam > 1` and `0 < delta < 1`, then `M` satisfies
`isCentralDP M (rdpToDpOptimalEps eps delta) delta` (and when at least one neighboring pair
exists, the objective image is bounded below so `rdpToDpOptimalEps eps delta` is at most
`rdpToDpEps lam (eps lam) delta` for every `lam > 1`). -/
theorem isCentralDP_of_isRenyiDP [Fintype Y] {n : ℕ}
    {M : (Fin n → X) → Y → ℝ} (hM : IsDiscreteMarkovKernel M)
    {eps : ℝ → ℝ} {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1)
    (hRdp : ∀ lam : ℝ, 1 < lam → isRenyiDP hM lam (eps lam)) :
    isCentralDP M (rdpToDpOptimalEps eps delta) delta := by
  rw [isCentralDP_iff]
  intro D D' hAdj S
  have heps_nn : ∀ lam : ℝ, 1 < lam → 0 ≤ eps lam := by
    intro lam hlam
    have hle := hRdp lam hlam hAdj
    have h0 : (0 : EReal) ≤
        ((@renyiDiv Y ⊤ (ENNReal.ofReal lam)
          (@IsDiscreteMarkovKernel.toMeasure _ Y _ ⊤ _ hM D)
          (@IsDiscreteMarkovKernel.toMeasure _ Y _ ⊤ _ hM D') : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_nonneg _
    exact EReal.coe_nonneg.mp (h0.trans hle)
  have hlog1d_le : Real.log (1 - delta) ≤ rdpToDpOptimalEps eps delta := by
    refine le_csInf ⟨rdpToDpEps 2 (eps 2) delta, ⟨2, by norm_num, rfl⟩⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hpow : (1 : ℝ) ^ lam * (1 : ℝ) ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps lam) := by
      simp only [Real.one_rpow, mul_one]
      exact Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hlam.le) (heps_nn lam hlam))
    have hsc := rdpToDp_scalar_bound hlam hdelta zero_lt_one zero_lt_one hpow
    rw [Real.log_le_iff_le_exp (sub_pos.mpr hdelta1)]
    linarith
  have h1d_le_exp : 1 - delta ≤ Real.exp (rdpToDpOptimalEps eps delta) :=
    (Real.log_le_iff_le_exp (sub_pos.mpr hdelta1)).mp hlog1d_le
  set p : ℝ := ∑ y ∈ S, M D y
  set q : ℝ := ∑ y ∈ S, M D' y
  have hq_nn : 0 ≤ q := (hM D').sum_finset_nonneg S
  change p ≤ Real.exp (rdpToDpOptimalEps eps delta) * q + delta
  have hne : ((fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1).Nonempty :=
    ⟨rdpToDpEps 2 (eps 2) delta, ⟨2, by norm_num, rfl⟩⟩
  have hforall : ∀ x ∈ (fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1,
      p ≤ Real.exp x * q + delta := by
    rintro _ ⟨lam, hlam, rfl⟩
    exact (isCentralDP_iff.mp
      (isCentralDP_of_isRenyiDP_at hM hlam hdelta (hRdp lam hlam))) hAdj S
  rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
  · have hx2 := hforall (rdpToDpEps 2 (eps 2) delta) ⟨2, by norm_num, rfl⟩
    rw [← hq0, mul_zero, zero_add] at hx2 ⊢
    exact hx2
  · by_cases hp_le : p ≤ delta
    · have hexp_pos : 0 < Real.exp (rdpToDpOptimalEps eps delta) :=
        (sub_pos.mpr hdelta1).trans_le h1d_le_exp
      linarith [mul_pos hexp_pos hq_pos]
    · push Not at hp_le
      have hpos : 0 < (p - delta) / q := div_pos (sub_pos.mpr hp_le) hq_pos
      have hlog_lb : ∀ x ∈ (fun lam ↦ rdpToDpEps lam (eps lam) delta) '' Set.Ioi 1,
          Real.log ((p - delta) / q) ≤ x := by
        intro x hx
        rw [Real.log_le_iff_le_exp hpos, div_le_iff₀ hq_pos]
        linarith [hforall x hx]
      have hle_sInf : Real.log ((p - delta) / q) ≤ rdpToDpOptimalEps eps delta :=
        le_csInf hne hlog_lb
      have hexp := (Real.log_le_iff_le_exp hpos).mp hle_sInf
      rw [div_le_iff₀ hq_pos] at hexp
      linarith

end RdpToDp

/-! ### 2. Adaptive Sequential Composition of RDP -/

section SequentialComposition

variable {X Y₁ Y₂ : Type*}

/-- Adaptive sequential composition of a first-stage mechanism `M₁ : (Fin n → X) → Y₁ → ℝ` and a
second-stage mechanism `M₂ : (Fin n → X) → Y₁ → Y₂ → ℝ` conditioned on the first output `y₁`. -/
def seqCompMech {n : ℕ} (M₁ : (Fin n → X) → Y₁ → ℝ)
    (M₂ : (Fin n → X) → Y₁ → Y₂ → ℝ) (D : Fin n → X) (y : Y₁ × Y₂) : ℝ :=
  M₁ D y.1 * M₂ D y.1 y.2

/-- Unfolding formula for `seqCompMech`. -/
lemma seqCompMech_def {n : ℕ} (M₁ : (Fin n → X) → Y₁ → ℝ)
    (M₂ : (Fin n → X) → Y₁ → Y₂ → ℝ) (D : Fin n → X) (y : Y₁ × Y₂) :
    seqCompMech M₁ M₂ D y = M₁ D y.1 * M₂ D y.1 y.2 :=
  rfl

/-- Adaptive sequential composition of discrete Markov kernels is a discrete Markov kernel. -/
lemma isDiscreteMarkovKernel_seqCompMech [Fintype Y₁] [Fintype Y₂] {n : ℕ}
    {M₁ : (Fin n → X) → Y₁ → ℝ} {M₂ : (Fin n → X) → Y₁ → Y₂ → ℝ}
    (hM₁ : IsDiscreteMarkovKernel M₁) (hM₂ : ∀ y₁ : Y₁, IsDiscreteMarkovKernel (fun D ↦ M₂ D y₁)) :
    IsDiscreteMarkovKernel (seqCompMech M₁ M₂) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun D y ↦ mul_nonneg (hM₁.nonneg D y.1) ((hM₂ y.1).nonneg D y.2), fun D ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [seqCompMech_def, ← Finset.mul_sum, (hM₂ _).sum_eq_one, mul_one]
  exact hM₁.sum_eq_one D

/-- Adaptive sequential composition of $(\lambda, \varepsilon_1)$-RDP and
$(\lambda, \varepsilon_2)$-RDP mechanisms satisfies $(\lambda, \varepsilon_1 + \varepsilon_2)$-RDP
for `1 < lam`. -/
theorem isRenyiDP_seqCompMech [Fintype Y₁] [Fintype Y₂] {n : ℕ}
    {M₁ : (Fin n → X) → Y₁ → ℝ} {M₂ : (Fin n → X) → Y₁ → Y₂ → ℝ}
    (hM₁ : IsDiscreteMarkovKernel M₁) (hM₂ : ∀ y₁ : Y₁, IsDiscreteMarkovKernel (fun D ↦ M₂ D y₁))
    {lam eps₁ eps₂ : ℝ} (hlam : 1 < lam)
    (hRdp₁ : isRenyiDP hM₁ lam eps₁)
    (hRdp₂ : ∀ y₁ : Y₁, isRenyiDP (hM₂ y₁) lam eps₂) :
    isRenyiDP (isDiscreteMarkovKernel_seqCompMech hM₁ hM₂) lam (eps₁ + eps₂) := by
  rw [isRenyiDP_iff_sum_pow_le _ hlam]
  have h1 := (isRenyiDP_iff_sum_pow_le hM₁ hlam).mp hRdp₁
  have h2 : ∀ y₁ : Y₁,
      ∀ ⦃D D' : Fin n → X⦄, HammingDistOne D D' →
        (∀ y₂ : Y₂, M₂ D' y₁ y₂ = 0 → M₂ D y₁ y₂ = 0) ∧
          ∑ y₂ ∈ Finset.univ.filter (fun y₂ : Y₂ ↦ 0 < M₂ D' y₁ y₂),
            M₂ D y₁ y₂ ^ lam * M₂ D' y₁ y₂ ^ (1 - lam) ≤ Real.exp ((lam - 1) * eps₂) :=
    fun y₁ ↦ (isRenyiDP_iff_sum_pow_le (hM₂ y₁) hlam).mp (hRdp₂ y₁)
  intro D D' hAdj
  obtain ⟨hdom₁, hsum₁⟩ := h1 hAdj
  refine ⟨fun ⟨y₁, y₂⟩ h0 ↦ ?_, ?_⟩
  · simp only [seqCompMech_def, mul_eq_zero] at h0 ⊢
    rcases h0 with h0₁ | h0₂
    · exact Or.inl (hdom₁ y₁ h0₁)
    · exact Or.inr ((h2 y₁ hAdj).1 y₂ h0₂)
  · have hterm_split : ∀ (y₁ : Y₁) (y₂ : Y₂),
        (if 0 < seqCompMech M₁ M₂ D' (y₁, y₂) then
          seqCompMech M₁ M₂ D (y₁, y₂) ^ lam * seqCompMech M₁ M₂ D' (y₁, y₂) ^ (1 - lam) else 0) =
        (if 0 < M₁ D' y₁ then M₁ D y₁ ^ lam * M₁ D' y₁ ^ (1 - lam) else 0) *
          (if 0 < M₂ D' y₁ y₂ then M₂ D y₁ y₂ ^ lam * M₂ D' y₁ y₂ ^ (1 - lam) else 0) := by
      intro y₁ y₂
      have ha_nn : 0 ≤ M₁ D' y₁ := hM₁.nonneg D' y₁
      have hb_nn : 0 ≤ M₂ D' y₁ y₂ := (hM₂ y₁).nonneg D' y₂
      have hpos_iff : 0 < M₁ D' y₁ * M₂ D' y₁ y₂ ↔ 0 < M₁ D' y₁ ∧ 0 < M₂ D' y₁ y₂ :=
        ⟨fun h ↦ ⟨pos_of_mul_pos_left h hb_nn, pos_of_mul_pos_right h ha_nn⟩,
          fun ⟨ha', hb'⟩ ↦ mul_pos ha' hb'⟩
      simp only [seqCompMech_def, hpos_iff]
      by_cases h1p : 0 < M₁ D' y₁ <;> by_cases h2p : 0 < M₂ D' y₁ y₂
      · simp only [h1p, h2p, and_self, ↓reduceIte]
        rw [Real.mul_rpow (hM₁.nonneg D y₁) ((hM₂ y₁).nonneg D y₂),
          Real.mul_rpow ha_nn hb_nn]
        ring
      · simp [h1p, h2p]
      · simp [h1p, h2p]
      · simp [h1p, h2p]
    calc
      ∑ y ∈ Finset.univ.filter (fun y : Y₁ × Y₂ ↦ 0 < seqCompMech M₁ M₂ D' y),
          seqCompMech M₁ M₂ D y ^ lam * seqCompMech M₁ M₂ D' y ^ (1 - lam)
        = ∑ y : Y₁ × Y₂, if 0 < seqCompMech M₁ M₂ D' y then
            seqCompMech M₁ M₂ D y ^ lam * seqCompMech M₁ M₂ D' y ^ (1 - lam) else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ y₁ : Y₁, ∑ y₂ : Y₂,
            (if 0 < M₁ D' y₁ then M₁ D y₁ ^ lam * M₁ D' y₁ ^ (1 - lam) else 0) *
              (if 0 < M₂ D' y₁ y₂ then M₂ D y₁ y₂ ^ lam * M₂ D' y₁ y₂ ^ (1 - lam) else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
          exact hterm_split y₁ y₂
      _ = ∑ y₁ : Y₁, (if 0 < M₁ D' y₁ then M₁ D y₁ ^ lam * M₁ D' y₁ ^ (1 - lam) else 0) *
            (∑ y₂ ∈ Finset.univ.filter (fun y₂ : Y₂ ↦ 0 < M₂ D' y₁ y₂),
              M₂ D y₁ y₂ ^ lam * M₂ D' y₁ y₂ ^ (1 - lam)) := by
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_filter]
      _ ≤ ∑ y₁ : Y₁, (if 0 < M₁ D' y₁ then M₁ D y₁ ^ lam * M₁ D' y₁ ^ (1 - lam) else 0) *
            Real.exp ((lam - 1) * eps₂) := by
          refine Finset.sum_le_sum fun y₁ _ ↦ mul_le_mul_of_nonneg_left (h2 y₁ hAdj).2 ?_
          split_ifs
          · exact mul_nonneg (Real.rpow_nonneg (hM₁.nonneg D y₁) lam)
              (Real.rpow_nonneg (hM₁.nonneg D' y₁) (1 - lam))
          · exact le_rfl
      _ = (∑ y₁ ∈ Finset.univ.filter (fun y₁ : Y₁ ↦ 0 < M₁ D' y₁),
            M₁ D y₁ ^ lam * M₁ D' y₁ ^ (1 - lam)) * Real.exp ((lam - 1) * eps₂) := by
          rw [← Finset.sum_mul, Finset.sum_filter]
      _ ≤ Real.exp ((lam - 1) * eps₁) * Real.exp ((lam - 1) * eps₂) :=
          mul_le_mul_of_nonneg_right hsum₁ (Real.exp_nonneg _)
      _ = Real.exp ((lam - 1) * (eps₁ + eps₂)) := by
          rw [← Real.exp_add]
          congr 1
          ring

end SequentialComposition

end Papers.arxiv_2107_08763
